import ProximityPrize.SubmissionBinaryLower.FourthPrRate48
import ProximityPrize.SubmissionBinaryLower.Line60
set_option Elab.async false
set_option linter.all false
noncomputable section
section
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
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
local notation "L" =>AlgebraicClosure K
variable {A R:K-> K[X]} {a b c i l:K} {n:ℕ} {o:L}
theorem uAtK (ea:u.umI A R a i) (eb:u.umI A R b l)
 (ok:i≠l->n+udI.ord o (p.r u.z)<=udI.ord o (dif A R i l)):
 u.wnV a b≠0->n<=udI.ord o (u.wnV a b):=by
 intro nz
 obtain ⟨_,d,pa,sa⟩:=ea
 obtain ⟨_,e,pb,sb⟩:=eb
 have mul:=u.uAtL pa sa pb sb
 have nd:(d*e)*dif A R i l≠0:=mul ▸ mul_ne_zero u.hz.rn nz
 have il:i≠l:=by
  rintro rfl
  exact right_ne_zero_of_mul nd (by rw[dif,CharTwo.add_self_eq_zero])
 have hh:=congrArg (udI.ord o) mul
 rw[udI.wsm o (mul_ne_zero u.hz.rn nz),udI.wsm o nd] at hh
 have:=ok il
 omega
theorem uAtM (hq:q=1\/q=2) (ea:u.umI A R a i) (eb:u.umI A R b l)
 (nn:0<n) (ok:i≠l->n<=width R v.t (excess v u.z) i l-(dif A R i l).natDegree):
 u.wnV a b≠0->(u.wnV a b).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree:=by
 by_cases h:a=b
 ·subst b
  rw[u.VR6,sub_self,sub_self,map_zero,zero_mul,add_zero]
  exact fun z=>False.elim (z rfl)
 exact u.uBlU hq ea eb h nn ok
theorem uDy1 (ha:a∈u.V)
 (ab:u.wnV a b≠0->(u.wnV a b).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree)
 (ac:u.wnV a c≠0->(u.wnV a c).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree):
 (X:L[X])^n∣umM ((uhC (fun y=>y^q) w.P a b c).map N47.ι) none:=by
 apply Ledger.top60
 intro nz
 have nd:=mul_ne_zero (u.dn ha) nz
 have ub:(u.denom a*uhC (fun y=>y^q) w.P a b c).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree:=by
  rw[u.uBPY] at nd ⊢
  by_cases z:u.wnV a b=0
  ·rw[z,mul_zero,sub_zero] at nd ⊢
   exact (Nat.add_le_add_right (natDegree_C_mul_le _ _) _).trans (ac (right_ne_zero_of_mul nd))
  have u1:=(Nat.add_le_add_right (natDegree_C_mul_le (c^q-a^q) _) _).trans (ab z)
  by_cases t:u.wnV a c=0
  ·rw[t,mul_zero,zero_sub,natDegree_neg]
   exact u1
  have u2:=(Nat.add_le_add_right (natDegree_C_mul_le (b^q-a^q) _) _).trans (ac t)
  exact (Nat.add_le_add_right (natDegree_sub_le _ _) _).trans (by omega)
 rw[natDegree_mul (u.dn ha) nz,denom,natDegree_mul (u.good _ ha).rn v.tn] at ub
 rw[u.same a ha] at ub
 omega
theorem uDyz (hq:q=1\/q=2) (ch:Chosen u g B)
 (ha:a∈u.V) (ne:a≠b) (nn:0<n) (rn:zmap o (p.r a)≠0)
 (ab:u.wnV a b≠0->n<=udI.ord o (u.wnV a b))
 (ac:u.wnV a c≠0->n<=udI.ord o (u.wnV a c)):
 (X:L[X])^n∣umM ((uhC (fun y=>y^q) w.P a b c).map N47.ι) (some o):=by
 have tn:zmap o v.t≠0:=by
  have e:=((zcop _ _).mp (u.qBo hq ch ne)) o
  rw[u.qEh,map_mul] at e
  refine e.resolve_right ?_
  intro h
  have:=ab (fun t=>right_ne_zero_of_mul h (by rw[t,map_zero]))
  rw[udI.ws2 (right_ne_zero_of_mul h)] at this
  omega
 have den:zmap o (u.denom a)≠0:=by rw[denom,map_mul];exact mul_ne_zero rn tn
 have aux (x:K) (h:u.wnV a x≠0->n<=udI.ord o (u.wnV a x)):
  (X-C o)^n∣(u.wnV a x).map N47.ι:=by
  by_cases e:u.wnV a x=0
  ·simp[e]
  exact (le_rootMultiplicity_iff (udI.mapped e)).mp (h e)
 apply Ledger.uCDN
 intro nz
 have ht:n<=udI.ord o (u.denom a*uhC (fun y=>y^q) w.P a b c):=by
  apply (le_rootMultiplicity_iff (udI.mapped (mul_ne_zero (u.dn ha) nz))).mpr
  rw[u.uBPY,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul]
  exact dvd_sub (dvd_mul_of_dvd_right (aux c ac) _) (dvd_mul_of_dvd_right (aux b ab) _)
 rwa [udI.wsm o (mul_ne_zero (u.dn ha) nz),udI.ws2 den,zero_add] at ht
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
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
local notation "L" =>AlgebraicClosure K
variable {A R:K-> K[X]} {a b c i l:K} {n:ℕ} {o:L}
section
theorem uCB2 (e:u.umI A R a i)
 {k:I} (h:k∈uff D (A i) (R i*v.t) v.t):
 k∈uff D (u.numer a) (u.denom a) v.t:=by
 obtain ⟨_,d,ha,hb⟩:=e
 obtain ⟨m,t,y⟩:=Finset.mem_filter.mp h
 refine Finset.mem_filter.mpr ⟨m,t,?_⟩
 rw[ha,denom,hb,mul_assoc,eval_mul,y]
 simp only[eval_mul]
 ring
theorem uDG8 (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6<=W.card)
 (e:u.umI A R a i) {k:I}
 (lowk:1<=(x.d u.z u.hz.mem).D.k k)
 (hit:k∈uff (x.d u.z u.hz.mem).D (A i) (R i*v.t) v.t):
 (w.P a).eval (BinaryIRSProfile.domain k)=u₀ k+a^q*u₁ k:=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨_,t,r⟩:=Finset.mem_filter.mp (u.uCB2 e hit)
 have yn (y:K) (h:y∈W):(u.denom y).eval (BinaryIRSProfile.domain k)≠0:=by
  rw[denom,eval_mul];exact mul_ne_zero (usH (all _ h).sn k) t
 have zn:(u.denom u.z).eval (BinaryIRSProfile.domain k)≠0:=by
  rw[denom,eval_mul];exact mul_ne_zero (usH ch.rn k) t
 have low:1<=g.k k:=by rw[<-d.orders];exact lowk
 have h:=u.rigid x hq (fun y h=>(all y h).mem) sz k low yn zn a
 have r':(u.denom u.z).eval (BinaryIRSProfile.domain k)*(w.P a).eval (BinaryIRSProfile.domain k)+
  (v.u u.z a).eval (BinaryIRSProfile.domain k)=
  (u₀ k+u.z^q*u₁ k)*(u.denom a).eval (BinaryIRSProfile.domain k):=by
  rw[numer,eval_add,eval_mul,d.received] at r
  exact r
 apply mul_left_cancel₀ zn
 rw[mul_comm _ (u₀ k+a^q*u₁ k),<-h,mul_comm _ (u₀ k+u.z^q*u₁ k),<-r',add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem uCWt {Y₀:Finset K} {Z₀:Finset I} {r t m h:K[X]} {s:ℕ}
 (b:Ledger Y₀ D A R r t m h s Z₀) {k:I} (reg:k∈uc3.regular D)
 (hi:i∈Y₀) (score:(b.d (some (N47.x k))).scored i [N47.y D k]):
 k∈uff D (A i) (R i*t) t:=by
 obtain ⟨_,hw,p⟩:=b.mark k reg
 have e:=p i hi
 by_contra hn
 have ne:k∉uff D (A i) (R i*t) t\Z₀:=fun h=>hn (Finset.mem_sdiff.mp h).1
 norm_num[uc7.value,score,hw,wks,flag,ne] at e
end
section
local notation "μ" =>N47.ι
variable {M:Finset L} {Z₀:Finset I} {E H:Finset K} {G:K[X]} {ρ:K-> K}
section
theorem u14 {a:K} {k:I} (hit:(w.P a).eval (BinaryIRSProfile.domain k)=u₀ k+a^q*u₁ k):
 ((w.P a).map μ).eval (N47.x k)=μ (u₀ k)+μ (a^q)*μ (u₁ k):=by
 rw[N47.x,eval_map_apply,hit,map_add,map_mul]
theorem uCRY (hq:q=1\/q=2) (ch:Chosen u g B)
 (b:Ledger H D A R (p.r u.z) v.t U G (excess v u.z) Z₀)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (s:Option L) (k:List L) (hs:s∈places M) (hk:k∈(b.d s).d.keys):
 ∃d e:L[X],∀a∈E,(b.d s).scored (ρ a) k->
   (X:L[X])^(((b.d s).past k).card+1)∣umM ((w.P a).map μ) s-(d+C (μ (a^q))*e):=by
 have inj:Function.Injective (fun a:K=>μ (a^q)):=by
  intro a b h
  by_contra ne
  exact uAkW hq ne (N47.ι.injective h)
 let q0 a:=a∈E/\(b.d s).scored (ρ a) k
 let n:=((b.d s).past k).card+1
 obtain ⟨d,e,match0⟩:=uDyx _ (fun a=>umM ((w.P a).map μ) s) q0 n inj (by
  rintro a i j ⟨ha,sa⟩ ⟨hi,si⟩ ⟨hj,sj⟩ ne
  rw[<-uDyy (fun y=>y^q) w.P]
  have step (l:K) (sl:(b.d s).scored (ρ l) k):n<=(b.d s).cnt (ρ a) (ρ l):=
   (b.d s).qEz hk sa sl
  have ra:=real a ha
  have ri:=real i hi
  have rj:=real j hj
  have nn:0<n:=Nat.succ_pos _
  cases s with
  | none=>
   apply u.uDy1 ra.2.1
   ·exact u.uAtM hq ra.2 ri.2 nn (fun h=>(step i si).trans (b.inp _ ra.1 _ ri.1 h))
   exact u.uAtM hq ra.2 rj.2 nn (fun h=>(step j sj).trans (b.inp _ ra.1 _ rj.1 h))
  | some o=>
   have hm:o∈M:=by simpa [places] using hs
   have rn:=avoid a ha o (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,k,hk⟩))
   have on (j:K) (hj:j∈H) (h:ρ a≠j):
    (b.d (some o)).cnt (ρ a) j+udI.ord o (p.r u.z)<=udI.ord o (dif A R (ρ a) j):=by
    by_cases grid:o∈Finset.univ.image N47.x
    ·obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp grid
     exact b.atp k _ ra.1 _ hj h
    exact (b.out _ grid).2.2 _ ra.1 _ hj h
   apply u.uDyz hq ch ra.2.1 ne nn rn
   ·exact u.uAtK ra.2 ri.2 (fun h=>(Nat.add_le_add_right (step i si) _).trans (on _ ri.1 h))
   exact u.uAtK ra.2 rj.2 (fun h=>(Nat.add_le_add_right (step j sj) _).trans (on _ rj.1 h)))
 exact ⟨d,e,fun a ha sa=>match0 _ ⟨ha,sa⟩⟩
end
section
def VU3 (D:ubN) (t:K[X]) (k:I):Prop:=
 D.k k=2\/(t.eval (BinaryIRSProfile.domain k)≠0/\(D.k k=1\/D.k k=3))
theorem u5D (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6<=W.card)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) Z₀)
 (real:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0):
 ∃d e:Option L->List L-> L[X],
  (∀k:I,VU3 (x.d u.z u.hz.mem).D v.t k->
    d (some (N47.x k)) [N47.y (x.d u.z u.hz.mem).D k]=C (μ (u₀ k))/\
    e (some (N47.x k)) [N47.y (x.d u.z u.hz.mem).D k]=C (μ (u₁ k)))/\
  ∀a∈E,b.uAni d e M (ρ a) (μ (a^q)) ((w.P a).map μ):=by
 let D:=(x.d u.z u.hz.mem).D
 have loc (s:Option L) (k:List L):
  ∃d e:L[X],(∀j:I,VU3 D v.t j->s=some (N47.x j)->k=[N47.y D j]->
    d=C (μ (u₀ j))/\e=C (μ (u₁ j)))/\
    (s∈places M->k∈(b.d s).d.keys->∀a∈E,(b.d s).scored (ρ a) k->
     (X:L[X])^(((b.d s).past k).card+1)∣umM ((w.P a).map μ) s-(d+C (μ (a^q))*e)):=by
  by_cases m:∃j:I,VU3 D v.t j/\s=some (N47.x j)/\k=[N47.y D j]
  ·obtain ⟨j,hj,rfl,rfl⟩:=m
   refine ⟨C (μ (u₀ j)),C (μ (u₁ j)),?_,?_⟩
   ·intro l _ eq _
    have:=wfr (Option.some.inj eq)
    subst l
    exact ⟨rfl,rfl⟩
   intro _ _ a ha score
   have fit:j∈uff D (A (ρ a)) (R (ρ a)*v.t) v.t:=by
    rcases hj with h2|⟨ht,h1|h3⟩
    ·exact uCWt b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩) (real a ha).1 score
    ·exact ((b.mark13 j ht).2 h1).2.2 _ (real a ha).1 score
    ·exact ((b.mark13 j ht).1 h3).2.2 _ (real a ha).1 score
   have lowk:1<=D.k j:=by rcases hj with h2|⟨_,h1|h3⟩<;>omega
   have ht:=u.uDG8 x hq ch all sz (real a ha).2 lowk fit
   rw[uc7.uoA,Finset.card_empty,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,
     eval_sub,umM,taylor_eval,zero_add,u14 ht]
   simp
  have off (d e:L[X]):
   ∀j:I,VU3 D v.t j->s=some (N47.x j)->k=[N47.y D j]->
    d=C (μ (u₀ j))/\e=C (μ (u₁ j)):=
   fun j hj hs hk=>False.elim (m ⟨j,hj,hs,hk⟩)
  by_cases ok:s∈places M/\k∈(b.d s).d.keys
  ·obtain ⟨d,e,p⟩:=u.uCRY hq ch b real avoid s k ok.1 ok.2
   exact ⟨d,e,off _ _,fun _ _=>p⟩
  exact ⟨0,0,off _ _,fun hs hk=>False.elim (ok ⟨hs,hk⟩)⟩
 choose d e mark cert using loc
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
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
local notation "L" =>AlgebraicClosure K
variable {A R:K-> K[X]} {a b c i l:K} {n:ℕ} {o:L}
local notation "μ" =>N47.ι
variable {M:Finset L} {Z₀:Finset I} {E H:Finset K} {G:K[X]} {ρ:K-> K}
theorem uD2O {z:K} {A:K[X]} {T:Finset I} (d:NativeAt g z A T) (i:I)
 (zero:d.D.k i=0):¬upD.val d.D i (d.D.y i):=by
 intro e
 have no:=uAiJ d i
 rw[zero,mul_zero,zero_add,zFw,zB1,uul,uul] at no
 let a:=BinaryIRSProfile.domain i
 let b:=d.D.y i
 have ok (F:BiPoly K) (h:(F.map (evalRingHom a)).eval b=0):
  OrdinaryOrder (shiftBi a b F) 1:=by
  intro j k l
  obtain rfl:j=0:=by omega
  obtain rfl:k=0:=by omega
  have v:(F.eval (C b)).comp (C a+X)=(shiftBi a b F).coeff 0:=by
   rw[coeff_zero_eq_eval_zero]
   unfold shiftBi
   rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
   have g:=(Polynomial.eval_map_apply (f:=compRingHom (C a+X)) (p:=F) (C b)).symm
   simpa only [coe_compRingHom,C_comp] using g
  rw[<-v,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,upD.evalbi,eval_C,h]
 exact no.elim (fun n=>n (ok _ e.1)) (fun n=>n (ok _ e.2))
theorem uCC1 (D:ubN) (i:I) (P Q:K[X]) (c:K)
 (n:Q.eval (BinaryIRSProfile.domain i)≠0)
 (fit:P.eval (BinaryIRSProfile.domain i)=c*Q.eval (BinaryIRSProfile.domain i))
 (graph:liftC D P Q=0) (hit:0<udI.ord (N47.x i) (weI D P Q)):
 upD.val D i c:=by
 let a:=BinaryIRSProfile.domain i
 have v:(weI D P Q).eval a=0:=by
  by_contra ne
  have nx:zmap (N47.x i) (weI D P Q)≠0:=by
   rw[zapply,N47.x,eval_map_apply]
   exact fun h=>ne (N47.ι.injective (h.trans (map_zero μ).symm))
  exact (Nat.ne_of_gt hit) (udI.ws2 nx)
 have y:(wnC D P Q).eval a=0:=by
  have h:=congrArg (Polynomial.eval a) graph
  rw[liftC,eval_add,eval_mul,eval_mul,v,mul_zero,add_zero,eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_left n
 change P.eval a=c*Q.eval a at fit
 have h:(weI D P Q).eval a=(Q.eval a)^4*(weI D (C c) 1).eval a:=by
  simp only[weI,eval_mul,eval_add,eval_pow,eval_C,eval_one,fit]
  ring
 have f:(wnC D P Q).eval a=(Q.eval a)^5*(wnC D (C c) 1).eval a:=by
  simp only[wnC,eval_mul,eval_add,eval_pow,eval_C,eval_one,fit]
  ring
 rw[f,jZJ,upD.evalbi,eval_C] at y
 rw[h,xqW,upD.evalbi,eval_C] at v
 exact ⟨(mul_eq_zero.mp y).resolve_left (pow_ne_zero _ n),(mul_eq_zero.mp v).resolve_left (pow_ne_zero _ n)⟩
def u3o (x:Pin f w g P Az) (i:I) (z c:K):Prop:=
 (u.denom z).eval (BinaryIRSProfile.domain i)*c+(v.u u.z z).eval (BinaryIRSProfile.domain i)=
 (u₀ i+z^q*u₁ i)*(u.denom u.z).eval (BinaryIRSProfile.domain i)
theorem uAl3 (x:Pin f w g P Az) (hq:q=1\/q=2) (i:I) (zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0)
 (ha:u.u3o x i a c) (hb:u.u3o x i b c) (ne:a≠b):
 c=(x.d u.z u.hz.mem).D.y i:=by
 let k:=BinaryIRSProfile.domain i
 let A:=p.r₀.eval k*v.t.eval k*c+u.z^q*v.V.eval k-u₀ i*(u.denom u.z).eval k
 let B:=p.r₁.eval k*v.t.eval k*c+v.V.eval k-u₁ i*(u.denom u.z).eval k
 have id0 (t:K):u.u3o x i t c↔A+t^q*B=0:=by
  unfold u3o
  rw[<-sub_eq_zero]
  apply iff_of_eq
  apply congrArg (·=(0:K))
  unfold A B
  change ((p.r₀+C (t^q)*p.r₁)*v.t).eval k*c+((C (u.z^q)+C (t^q))*v.V).eval k-_=_
  simp only[eval_add,eval_mul,eval_C]
  ring
 have m:=(id0 a).mp ha
 have n:=(id0 b).mp hb
 have bz:B=0:=(mul_eq_zero.mp (show (a^q-b^q)*B=0 by linear_combination m-n)).resolve_left
   (sub_ne_zero.mpr (uAkW hq ne))
 have e:=(id0 u.z).mpr (by linear_combination m+(u.z^q-a^q)*bz)
 have vz:v.u u.z u.z=0:=by
  unfold Reduced.u
  rw[CharTwo.add_self_eq_zero,zero_mul]
 unfold u3o at e
 rw[vz,eval_zero,add_zero,mul_comm (u₀ i+u.z^q*u₁ i)] at e
 rw[(x.d u.z u.hz.mem).received]
 exact mul_left_cancel₀ zn e
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" =>Polynomial.X
section
def uua (F n j r reg n3:ℕ):ℕ:=
 (10485659713*0xe8d4a51000+1000478*F+0x8e1e4a9b9bb80*n+
  0x238708f54faa80*j+0xb10caa9ade00*r-
  2196610000000*reg-4682640000000*n3)/0xe8d4a51000
def u6h (F n j r reg n3:ℕ):Box:=⟨1048575,uua F n j r reg n3,20000,360026846,by decide⟩
structure ziD (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 motion:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 joint1:j<=n1
 manyE:2074000<=reg+n3
 defic:uua F n j r reg n3+4100*n+10050*(n1-j)<=14100*1476820+304272000
theorem uBYI {F n j r k reg n3 n1:ℕ} (h:ziD F n j r k reg n3 n1):uua F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhq (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=uua F n j r reg n3
 0xe8d4a51000*L+2196610000000*reg+4682640000000*n3 <=
   10485659713*0xe8d4a51000+1000478*F+0x8e1e4a9b9bb80*n+
   0x238708f54faa80*j+0xb10caa9ade00*r/\
 10485659713*0xe8d4a51000+1000478*F+0x8e1e4a9b9bb80*n+
   0x238708f54faa80*j+0xb10caa9ade00*r <
   0xe8d4a51000*(L+1)+2196610000000*reg+4682640000000*n3:=by
 dsimp only
 set S:=10485659713*0xe8d4a51000+1000478*F+0x8e1e4a9b9bb80*n+
   0x238708f54faa80*j+0xb10caa9ade00*r
 have hs:2196610000000*reg+4682640000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-2196610000000*reg-4682640000000*n3+2196610000000*reg+4682640000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-2196610000000*reg-4682640000000*n3) 0xe8d4a51000
 have hd2:=Nat.lt_div_mul_add (a:=S-2196610000000*reg-4682640000000*n3) (b:=0xe8d4a51000) (by decide)
 unfold uua
 constructor<;>linarith only[eq,hd1,hd2]
theorem uAv3 {F n j r k reg n3 n1:ℕ} (h:ziD F n j r k reg n3 n1):
 F<=0x25df36a94e4000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhq F n j r reg n3 many).2
 omega
theorem uCC3 {F n j r k reg n3 n1 A:ℕ} (h:ziD F n j r k reg n3 n1)
 (a:2500000*(6*A)+
    (3*(360026846+1)*213262500000+2500000*14099*14100*14101)*reg+
    (3*(360026846+1)*450000000000+2500000*19999*20000*20001)*n3 <=
    3*(360026846+1)*100050*F+
    2500000*((3*(360026846+1)*10000*10001-9999*10000*10001)*n+
             (3*(360026846+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (we8 2790 (uua F n j r reg n3+360026846*r+20000*k) 1048575)<
 Fintype.card (Col (u6h F n j r reg n3)):=by
 have c:=columns (u6h F n j r reg n3)
 simp only[u6h] at c ⊢
 have funds:=uAv3 h
 rcases h with ⟨h1,h2,h3,h4,h56,h7,manyE,h9⟩
 obtain ⟨_,hhi⟩:=uAhq F n j r reg n3 h56
 have hcap:1048575*2790<=uua F n j r reg n3+360026846*r+20000*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2790 (uua F n j r reg n3+360026846*r+20000*k) 1048575 hcap
 linarith only[c,mw,a,hhi,h4,funds,manyE,h1,h2,show r<=10933 by omega,Nat.zero_le reg,Nat.zero_le n3]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
section
open ug2
section
theorem uBlm {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:uAZJ ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix<=1640000) (few:n<=15000) (large:2074000<=reg+v)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:q<=dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+40500*1476820+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db<=g+a):
 ziD F n j db (db+dt+ix) reg v m/\
 5*uua F n j db reg v<E+5*(10000*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain ⟨hlo,_⟩:=uAhq F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(0xe8d4a51000:ℤ)*(uua F n j db reg v:ℤ)+2196610000000*reg+4682640000000*v <=
   10485659713*0xe8d4a51000+1000478*F+0x8e1e4a9b9bb80*n+
   0x238708f54faa80*j+0xb10caa9ade00*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,large,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uua F n j db reg v:ℤ)+4100*n+10050*((m-j:ℕ):ℤ)<=14100*1476820+304272000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+40500*1476820+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+40500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)<=dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uua F n j db reg v:ℤ)<E+5*(10000*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace uc7
variable (a:uc7)
theorem uDPx {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500):
 2500000*(6*a.uf3 360026846)+
  (3*(360026846+1)*213262500000+2500000*14099*14100*14101)<=
  3*(360026846+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.wmp 360026846 (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have hm:a.wdp k=14100:=by unfold wdp scale;rw[hw]
 have htri:=uk8 14100 360026846 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDP5 {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000):
 2500000*(6*a.uf3 360026846)+
  (3*(360026846+1)*450000000000+2500000*19999*20000*20001)<=
  3*(360026846+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.wmp 360026846 (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have hm:a.wdp k=20000:=by unfold wdp scale;rw[hw]
 have htri:=uk8 20000 360026846 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
def usz (M:Finset L):b.zkb M->Center L:=
 Sum.elim (fun z=>(b.d z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10000)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVS (M:Finset L):
 ug2.wk0 360026846 (b.usz f h u₀ u₁ M)=
   (∑v∈places M,(b.d v).uf3 360026846)+
   Z₀.card*Fintype.card (TriangleT 10000 360026846)+
   ucL D t*Fintype.card (TriangleT 20000 360026846):=by
 rw[ug2.wk0,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.usz f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.d x.val).wdp y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.usz f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10000:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.usz f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.d x_1.val).wdp x_2.val) 360026846))=
   ∑v∈places M,(b.d v).uf3 360026846:=by
  rw[<-Finset.sum_coe_sort (places M) (fun v=>(b.d v).uf3 360026846)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.d i.val).wdp k) 360026846))
 rw[hL]
include w
theorem uDJ2 (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈places M,(b.d v).uf3 360026846))+
  (3*(360026846+1)*213262500000+2500000*14099*14100*14101)*(regular D).card+
  (3*(360026846+1)*450000000000+2500000*19999*20000*20001)*D.n3 <=
  3*(360026846+1)*100050*b.funds M:=by
 let Creg:=3*(360026846+1)*213262500000+2500000*14099*14100*14101
 let C3:=3*(360026846+1)*450000000000+2500000*19999*20000*20001
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=wfr (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.d v).uf3 360026846))+Creg*(regular D).card+C3*D.n3<=_
 rw[funds,valR,valR3,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d _).uDPx mi mw
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by omega))).1 hk3
   exact (b.d _).uDP5 mi mw
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d _).qCU 360026846
theorem uC9C (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3) (zn:Z₀.card=D.n0)
 (a:ziD (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=u6h (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.wk0 B.T (b.usz f h u₀ u₁ M)+
  Fintype.card (we8 2790 (B.W+360026846*r.natDegree+20000*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC3 a
 dsimp only[u6h]
 rw[b.uBVS,zn]
 have sv:=b.uDJ2 w cl kcap
 have htn:=uk8 10000 360026846 (by decide)
 have htj:=uk8 20000 360026846 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 10000 360026846))+D.n0*((10000-1)*10000*(10000+1))=D.n0*(3*10000*(10000+1)*(360026846+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 10000 360026846))+D.n0*((10000-1)*10000*(10000+1))
      = D.n0*(6*Fintype.card (TriangleT 10000 360026846)+(10000-1)*10000*(10000+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 360026846))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(360026846+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 360026846))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 360026846)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 linarith only[sv,hn,hj]
theorem uCOz
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.usz f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 14100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usz,Sum.elim_inl,uc7.ulr,uc7.wdp,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem uCOr
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.usz f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usz,Sum.elim_inl,uc7.ulr,uc7.wdp,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem uCOj
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,4050<=k/\∃j,b.usz f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.d (some (x i))).wdp [y D i],by unfold uc7.wdp scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usz,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOb (i:I) (hi:i∈Z₀):
 ∃j,b.usz f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 10000:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCO7 (i:I) (hi:i∈J60 D t):
 ∃j,b.usz f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u5e (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.d none).ugd i
 | some v=>(b.d (some v)).ugd i+ukJ T 10000 v+ukJ (J60 D t) 20000 v
theorem uCTI (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5e T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.d (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5e,uc7.ugd,uc7.wmR,d,ukJ,no] at h
theorem uBS9 (M:Finset L)
 (h:ziD (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.funds M:=by
  unfold funds
  rw[wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=uAv3 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjC (T:Finset I) (i:K):
 b.reward M i+5*(10000*T.card+20000*ucL D t)<=
  5*(b.u5e T i none+∑v∈M,b.u5e T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.d v).ws9 i)
 rw[<-Finset.mul_sum,wg4 M (fun v=>(b.d v).ugd i)] at z
 change b.reward M i<=_ at z
 simp only[u5e,Finset.sum_add_distrib,u47 _ w.grid]
 change _<=5*((b.d none).ugd i+
   ((∑v∈M,(b.d (some v)).ugd i)+10000*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
abbrev zeV (M:Finset L):=u6h (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B-> L}
theorem uBAa
 (p:b.wib f h u₀ u₁ M i z A T)
 (check:Meets (b.usz f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5e T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.d v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.d v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5e,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[(p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.d (some (x m))).ugd i=0:=by
    rw[dry]
    exact uc7.blank.wl6 (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhJ (N:Motion L (b.zeV M)) (m:N.m=2790)
 (p:b.wib f h u₀ u₁ M i z A T)
 {c:Col (b.zeV M)-> L}
 (check:Meets (b.usz f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.zeV M).W<b.reward M i+5*(10000*T.card+20000*ucL D t+2790*G.natDegree)):
 wer c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5e T i)
  (fun x hx e=>ex x (b.uCTI T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAa f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAa f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjC w T i
 rw[m]
 omega
end
section
def VSh (M:Finset L):Prop:=
 ziD (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGZ (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:zaU D r t u ix) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476820<=good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.VSh M/\5*(b.zeV M).W<b.reward M i+5*(10000*l+20000*ucL D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.zcJ w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 have large:2074000<=(regular D).card+D.n3:=by
  have a0:D.n0+D.n1<=19610:=by exact_mod_cast pay.base.2.2.1
  have sz:=wvs D
  omega
 refine uBlm (a:=(S i).natDegree) ps wf (wvs D) pay.bounds.1 pay.bounds.2 large
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[wkd,cover] at er
 unfold N47.H at er
 clear*-er ok
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def Vx6 (q:ℕ):CapWitness:=
 ⟨true,1162,9173334317,150,113,428132,11942472876,(if q=1 then 21113710041 else 36257273228),0,0⟩
theorem uBkW {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (disj:Disjoint z0 z1)
 (h:W+4100*z0.card+10050*z1.card<=14100*1476820+304272000)
 (k0:∀i∈z0,10000<=v i) (k1:∀i∈z1,4050<=v i) (k2:∀i:I,i∉z0->i∉z1->14100<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(7050:ℤ)*((T.card:ℤ)-1476820)<=304272000:=by
 have lb (i:I):14100<=v i+(if i∈z0 then 4100 else 0)+(if i∈z1 then 10050 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 4100 else 0)<=4100*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 4100 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 10050 else 0)<=10050*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 10050 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem VD0 {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K-> K[X]} {Az:K->Finset I}
 (ok:b.VSh M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=20000)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*360026846)
 (wt:ubm Q wY<=(b.zeV M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10000<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,4050<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->14100<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have sz:ubm Q wY<=21500000000:=wt.trans (uBYI ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+4100*z0.card+10050*(ugf D t).card<=14100*1476820+304272000:=by
  rw[z0c]
  change ubm Q wY<=uua _ _ _ _ _ _ at wt
  clear*-wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 7050 20000 (q*360026846) 21500000000 304272000
   (Vx6 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkW (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" =>Polynomial.X
section
def uub (F n j r reg n3:ℕ):ℕ:=
 (9635279908*0xe8d4a51000+1088771*F+0x9aa90c3f4aa80*n+
  0x26a9ad38a86000*j+0xc0ac97948180*r-
  848706220000000*reg-0x4561b742c2b00*n3)/0xe8d4a51000
def jXR (F n j r reg n3:ℕ):Box:=⟨1048575,uub F n j r reg n3,18378,364799000,by decide⟩
structure zi5 (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 motion:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:uub F n j r reg n3+2950*n+8900*(n1-j)<=12950*1476820+300036000
theorem uAqI {F n j r k reg n3 n1:ℕ} (h:zi5 F n j r k reg n3 n1):uub F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhr (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=uub F n j r reg n3
 0xe8d4a51000*L+848706220000000*reg+0x4561b742c2b00*n3 <=
   9635279908*0xe8d4a51000+1088771*F+0x9aa90c3f4aa80*n+
   0x26a9ad38a86000*j+0xc0ac97948180*r/\
 9635279908*0xe8d4a51000+1088771*F+0x9aa90c3f4aa80*n+
   0x26a9ad38a86000*j+0xc0ac97948180*r <
   0xe8d4a51000*(L+1)+848706220000000*reg+0x4561b742c2b00*n3:=by
 dsimp only
 set S:=9635279908*0xe8d4a51000+1088771*F+0x9aa90c3f4aa80*n+
   0x26a9ad38a86000*j+0xc0ac97948180*r
 have hs:848706220000000*reg+0x4561b742c2b00*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-848706220000000*reg-0x4561b742c2b00*n3+848706220000000*reg+0x4561b742c2b00*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-848706220000000*reg-0x4561b742c2b00*n3) 0xe8d4a51000
 have hd2:=Nat.lt_div_mul_add (a:=S-848706220000000*reg-0x4561b742c2b00*n3) (b:=0xe8d4a51000) (by decide)
 unfold uub
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHR {F n j r k reg n3 n1:ℕ} (h:zi5 F n j r k reg n3 n1):
 F<=0x31bced02db0000:=by
 have up:=uAqI h
 have many:=h.many
 have lo:=(uAhr F n j r reg n3 many).2
 omega
theorem uCC4 {F n j r k reg n3 n1 A:ℕ} (h:zi5 F n j r k reg n3 n1)
 (a:2500000*(6*A)+
    (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)*reg+
    (3*(364799000+1)*0x65ff2bbef240+2500000*18849*18850*18851)*n3 <=
    3*(364799000+1)*100050*F+
    2500000*((3*(364799000+1)*10000*10001-9999*10000*10001)*n+
             (3*(364799000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (we8 2790 (uub F n j r reg n3+364799000*r+18378*k) 1048575)<
 Fintype.card (Col (jXR F n j r reg n3)):=by
 have c:=columns (jXR F n j r reg n3)
 simp only[jXR] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=uAhr F n j r reg n3 h56
 have hcap:1048575*2790<=uub F n j r reg n3+364799000*r+18378*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2790 (uub F n j r reg n3+364799000*r+18378*k) 1048575 hcap
 linarith only[c,mw,a,hhi,h4]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
section
open ug2
section
theorem uBln {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:uAZK ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:q<=dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+34750*1476820+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+34750*(l+j)) (degree:db<=g+a):
 zi5 F n j db (db+dt+ix) reg v m/\
 5*uub F n j db reg v<E+5*(10000*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain ⟨hlo,_⟩:=uAhr F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(0xe8d4a51000:ℤ)*(uub F n j db reg v:ℤ)+848706220000000*reg+0x4561b742c2b00*v <=
   9635279908*0xe8d4a51000+1088771*F+0x9aa90c3f4aa80*n+
   0x26a9ad38a86000*j+0xc0ac97948180*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uub F n j db reg v:ℤ)+2950*n+8900*((m-j:ℕ):ℤ)<=12950*1476820+300036000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+34750*1476820+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+34750*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)<=dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uub F n j db reg v:ℤ)<E+5*(10000*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def jY0 (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3)
def u0g (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if jY0 D v k/\20000<=a.d.wt k then a.d.wt k-5750 else a.d.wt k
def utw (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0g a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0g
    split<;>omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem uA8Y (D:ubN) (v:Option L) (k:List L):
 (a.utw D v).d.wt k <= a.d.wt k:=by
 change u0g a D v k<=a.d.wt k
 unfold u0g
 split<;>omega
theorem uCW1 (D:ubN) (v:Option L) (k:List L):
 (a.utw D v).wdp k <= a.wdp k:=by
 have h:=a.uA8Y D v k
 unfold wdp scale
 omega
theorem uBPx (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.utw D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.wmR i) fun k _=>a.uCW1 D v k
theorem VHv {i:I} (hi:D.k i=2\/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:20000<=t):
 (a.utw D (some (x i))).wdp [y D i]=scale (t-5750):=by
 have h:jY0 D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi⟩
 change scale (u0g a D (some (x i)) [y D i])=_
 rw[u0g,hw,ite_eq_left ⟨h,ht⟩]
theorem uCW9 {i:I} (hi:D.k i=1):
 (a.utw D (some (x i))).wdp [y D i]=a.wdp [y D i]:=by
 have h:¬jY0 D (some (x i)) [y D i]:=by
  rintro ⟨j,hj,_,h⟩
  have:=wfr (Option.some.inj hj)
  subst j
  omega
 change scale (u0g a D (some (x i)) [y D i])=_
 rw[u0g,ite_eq_right (fun q=>h q.1)]
 rfl
theorem qZP (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT ((a.utw D v).wdp k) 364799000))<=3*(364799000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.utw D v).wmp 364799000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8Y D v k) _))
theorem Fww (D:ubN) (v:Option L):
 2500000*(6*(a.utw D v).uf3 364799000)<=3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.qZP D v hj
theorem uDPy (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.utw D v).wdp k=12950):
 2500000*(6*(a.utw D v).uf3 364799000)+
  (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.utw D v).wdp j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.qZP D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 12950 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDP6 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.utw D v).wdp k=18850):
 2500000*(6*(a.utw D v).uf3 364799000)+
  (3*(364799000+1)*0x65ff2bbef240+2500000*18849*18850*18851)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.utw D v).wdp j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.qZP D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18850 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev zHy (v:Option L):uc7:=(b.d v).utw D v
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
def us0 (M:Finset L):b.zkb M->Center L:=
 Sum.elim (fun z=>(b.zHy z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10000)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVT (M:Finset L):
 ug2.wk0 364799000 (b.us0 f h u₀ u₁ M)=
   (∑v∈places M,(b.zHy v).uf3 364799000)+
   Z₀.card*Fintype.card (TriangleT 10000 364799000)+
   ucL D t*Fintype.card (TriangleT 20000 364799000):=by
 rw[ug2.wk0,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.us0 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.zHy x.val).wdp y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us0 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10000:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.us0 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.zHy x_1.val).wdp x_2.val) 364799000))=
   ∑v∈places M,(b.zHy v).uf3 364799000:=by
  rw[<-Finset.sum_coe_sort (places M) (fun v=>(b.zHy v).uf3 364799000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.zHy i.val).wdp k) 364799000))
 rw[hL]
include w
theorem uDJ3 (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈places M,(b.zHy v).uf3 364799000))+
  (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)*(regular D).card+
  (3*(364799000+1)*0x65ff2bbef240+2500000*18849*18850*18851)*D.n3 <=
  3*(364799000+1)*100050*b.funds M:=by
 let Creg:=3*(364799000+1)*77984887500000+2500000*12949*12950*12951
 let C3:=3*(364799000+1)*0x65ff2bbef240+2500000*18849*18850*18851
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=wfr (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.zHy v).uf3 364799000))+Creg*(regular D).card+C3*D.n3<=_
 rw[funds,valR,valR3,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d _).uDPy D (some (x i)) mi mw ((b.d (some (x i))).VHv (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by omega))).1 hk3
   exact (b.d _).uDP6 D (some (x i)) mi mw ((b.d (some (x i))).VHv (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d _).Fww D _
theorem uC9E (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3) (zn:Z₀.card=D.n0)
 (a:zi5 (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=jXR (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.wk0 B.T (b.us0 f h u₀ u₁ M)+
  Fintype.card (we8 2790 (B.W+364799000*r.natDegree+18378*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC4 a
 dsimp only[jXR]
 rw[b.uBVT,zn]
 have sv:=b.uDJ3 w cl kcap
 have htn:=uk8 10000 364799000 (by decide)
 have htj:=uk8 20000 364799000 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 10000 364799000))+D.n0*((10000-1)*10000*(10000+1))=D.n0*(3*10000*(10000+1)*(364799000+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 10000 364799000))+D.n0*((10000-1)*10000*(10000+1))
      = D.n0*(6*Fintype.card (TriangleT 10000 364799000)+(10000-1)*10000*(10000+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 364799000))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(364799000+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 364799000))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 364799000)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 linarith only[sv,hn,hj]
theorem uCO0
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.us0 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12950:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).VHv (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us0,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,zHy,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOs
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us0 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 18850:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).VHv (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us0,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,zHy,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOk
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,4050<=k/\∃j,b.us0 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.zHy (some (x i))).wdp [y D i],by rw[zHy,uc7.uCW9 _ h1];unfold uc7.wdp scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us0,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOc (i:I) (hi:i∈Z₀):
 ∃j,b.us0 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 10000:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCO8 (i:I) (hi:i∈J60 D t):
 ∃j,b.us0 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8b (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.zHy v).credit i
theorem uDHn (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U):
 b.reward M i <= b.u8b M i + 5750*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 5750 else 0)<=5750*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward u8b
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.jY0 D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.mark j inR
   have p:=bd i hi
   change (b.d (some (x j))).scored i [y D j] at sc
   rw[uc7.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:wks D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact ((b.mark13 j (a.clear j (by omega))).1 three).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.jY0 D v k/\d.scored i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[wfr (Option.some.inj (hu.symm.trans hl))]
 have lim:5750*Uv.card<=(if v∈V then 5750 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 5750,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.scored i k then uc7.u0g d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0g
 by_cases sc:d.scored i k<;>by_cases goal:uc7.jY0 D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split)<;>omega
def u5f (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.zHy none).ugd i
 | some v=>(b.zHy (some v)).ugd i+ukJ T 10000 v+ukJ (J60 D t) 20000 v
theorem uCTJ (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5f T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.zHy (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5f,uc7.ugd,uc7.wmR,d,ukJ,no] at h
theorem uBTA (M:Finset L)
 (h:zi5 (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.funds M:=by
  unfold funds
  rw[wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=uCHR h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjD (T:Finset I) (i:K):
 b.u8b M i+5*(10000*T.card+20000*ucL D t)<=
  5*(b.u5f T i none+∑v∈M,b.u5f T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.zHy v).ws9 i)
 rw[<-Finset.mul_sum,wg4 M (fun v=>(b.zHy v).ugd i)] at z
 change b.u8b M i<=_ at z
 simp only[u5f,Finset.sum_add_distrib,u47 _ w.grid]
 change _<=5*((b.zHy none).ugd i+
   ((∑v∈M,(b.zHy (some v)).ugd i)+10000*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
abbrev zg3 (M:Finset L):=jXR (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B-> L}
theorem uBAb
 (p:b.wib f h u₀ u₁ M i z A T)
 (check:Meets (b.us0 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5f T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.zHy v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.zHy v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5f,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.uBPx _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.zHy (some (x m))).ugd i=0:=by
    apply uc7.uBPx
    rw[dry]
    exact uc7.blank.wl6 (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhK (N:Motion L (b.zg3 M)) (m:N.m=2790)
 (p:b.wib f h u₀ u₁ M i z A T)
 {c:Col (b.zg3 M)-> L}
 (check:Meets (b.us0 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.zg3 M).W<b.u8b M i+5*(10000*T.card+20000*ucL D t+2790*G.natDegree)):
 wer c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5f T i)
  (fun x hx e=>ex x (b.uCTJ T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAb f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAb f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjD w T i
 rw[m]
 omega
end
section
def XfL (M:Finset L):Prop:=
 zi5 (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGa (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:za5 D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476820<=good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.XfL M/\5*(b.zg3 M).W<b.u8b M i+5*(10000*l+20000*ucL D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.zcJ w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBln (a:=(S i).natDegree) ps wf (wvs D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[wkd,cover] at er
 unfold N47.H at er
 have sw:=b.uDHn (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def FIO (q:ℕ):CapWitness:=
 ⟨true,1147,9828572482,140,113,428132,11776476672,(if q=1 then 21602952002 else 37318755251),0,0⟩
theorem uBkX {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (disj:Disjoint z0 z1)
 (h:W+2950*z0.card+8900*z1.card<=12950*1476820+300036000)
 (k0:∀i∈z0,10000<=v i) (k1:∀i∈z1,4050<=v i) (k2:∀i:I,i∉z0->i∉z1->12950<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6475:ℤ)*((T.card:ℤ)-1476820)<=300036000:=by
 have lb (i:I):12950<=v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 8900 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)<=2950*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 8900 else 0)<=8900*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 8900 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem VlU {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K-> K[X]} {Az:K->Finset I}
 (ok:b.XfL M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=18378)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*364799000)
 (wt:ubm Q wY<=(b.zg3 M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10000<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,4050<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->12950<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have sz:ubm Q wY<=21500000000:=wt.trans (uAqI ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+2950*z0.card+8900*(ugf D t).card<=12950*1476820+300036000:=by
  rw[z0c]
  change ubm Q wY<=uub _ _ _ _ _ _ at wt
  clear*-wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 6475 18378 (q*364799000) 21500000000 300036000
   (FIO q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkX (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" =>Polynomial.X
section
def uuc (F n j r reg n3:ℕ):ℕ:=
 (7272216207*0xe8d4a51000+1164689*F+0xb98acadb60000*n+
  0x2c4c3c5bf80b00*j+0xce1bea479a80*r-
  700271770000000*reg-0x4f02acb7b7100*n3)/0xe8d4a51000
def jN8 (F n j r reg n3:ℕ):Box:=⟨1048575,uuc F n j r reg n3,17180,339828630,by decide⟩
structure ziQ (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 motion:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:uuc F n j r reg n3+2950*n+10050*(n1-j)<=12100*1476820+322168000
theorem uBYJ {F n j r k reg n3 n1:ℕ} (h:ziQ F n j r k reg n3 n1):uuc F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhs (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=uuc F n j r reg n3
 0xe8d4a51000*L+700271770000000*reg+0x4f02acb7b7100*n3 <=
   7272216207*0xe8d4a51000+1164689*F+0xb98acadb60000*n+
   0x2c4c3c5bf80b00*j+0xce1bea479a80*r/\
 7272216207*0xe8d4a51000+1164689*F+0xb98acadb60000*n+
   0x2c4c3c5bf80b00*j+0xce1bea479a80*r <
   0xe8d4a51000*(L+1)+700271770000000*reg+0x4f02acb7b7100*n3:=by
 dsimp only
 set S:=7272216207*0xe8d4a51000+1164689*F+0xb98acadb60000*n+
   0x2c4c3c5bf80b00*j+0xce1bea479a80*r
 have hs:700271770000000*reg+0x4f02acb7b7100*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-700271770000000*reg-0x4f02acb7b7100*n3+700271770000000*reg+0x4f02acb7b7100*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-700271770000000*reg-0x4f02acb7b7100*n3) 0xe8d4a51000
 have hd2:=Nat.lt_div_mul_add (a:=S-700271770000000*reg-0x4f02acb7b7100*n3) (b:=0xe8d4a51000) (by decide)
 unfold uuc
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHS {F n j r k reg n3 n1:ℕ} (h:ziQ F n j r k reg n3 n1):
 F<=0x31bced02db0000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhs F n j r reg n3 many).2
 omega
theorem uCC5 {F n j r k reg n3 n1 A:ℕ} (h:ziQ F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    0xf57a346c28654a1eda0*(n1-j)+
    (3*(339828630+1)*0x7757a1eca2a0+2500000*12099*12100*12101)*reg+
    (3*(339828630+1)*0xad37c29ee600+2500000*17999*18000*18001)*n3 <=
    3*(339828630+1)*100050*F+
    2500000*((3*(339828630+1)*9150*9151-9149*9150*9151)*n+
             (3*(339828630+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (we8 2790 (uuc F n j r reg n3+339828630*r+17180*k) 1048575)<
 Fintype.card (Col (jN8 F n j r reg n3)):=by
 have c:=columns (jN8 F n j r reg n3)
 simp only[jN8] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=uAhs F n j r reg n3 h56
 have hcap:1048575*2790<=uuc F n j r reg n3+339828630*r+17180*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2790 (uuc F n j r reg n3+339828630*r+17180*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
section
open ug2
section
theorem uBlo {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:uAZL ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:q<=dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+30500*1476820+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+30500*(l+j)) (degree:db<=g+a):
 ziQ F n j db (db+dt+ix) reg v m/\
 5*uuc F n j db reg v<E+5*(9150*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain ⟨hlo,_⟩:=uAhs F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(0xe8d4a51000:ℤ)*(uuc F n j db reg v:ℤ)+700271770000000*reg+0x4f02acb7b7100*v <=
   7272216207*0xe8d4a51000+1164689*F+0xb98acadb60000*n+
   0x2c4c3c5bf80b00*j+0xce1bea479a80*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uuc F n j db reg v:ℤ)+2950*n+10050*((m-j:ℕ):ℤ)<=12100*1476820+322168000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+30500*1476820+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+30500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)<=dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uuc F n j db reg v:ℤ)<E+5*(9150*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def jMJ (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def u0h (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if jMJ D v k/\20000<=a.d.wt k then a.d.wt k-10000 else a.d.wt k
def uq8 (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0h a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0h
    split<;>omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem uA8Z (D:ubN) (v:Option L) (k:List L):
 (a.uq8 D v).d.wt k <= a.d.wt k:=by
 change u0h a D v k<=a.d.wt k
 unfold u0h
 split<;>omega
theorem uCW2 (D:ubN) (v:Option L) (k:List L):
 (a.uq8 D v).wdp k <= a.wdp k:=by
 have h:=a.uA8Z D v k
 unfold wdp scale
 omega
theorem uBPy (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.uq8 D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.wmR i) fun k _=>a.uCW2 D v k
theorem VTb {i:I} (hi:D.k i=2\/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:20000<=t):
 (a.uq8 D (some (x i))).wdp [y D i]=scale (t-10000):=by
 have h:jMJ D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0h a D (some (x i)) [y D i])=_
 rw[u0h,hw,ite_eq_left ⟨h,ht⟩]
theorem uA8p {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.uq8 D (some (x i))).wdp [y D i]=scale (a.d.wt [y D i]-10000):=by
 have h:jMJ D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0h a D (some (x i)) [y D i])=_
 rw[u0h,ite_eq_left ⟨h,by omega⟩]
theorem qCN (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT ((a.uq8 D v).wdp k) 339828630))<=3*(339828630+1)*100050*(a.d.wt k)^2:=by
 exact ((a.uq8 D v).wmp 339828630 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8Z D v k) _))
theorem Vlm (D:ubN) (v:Option L):
 2500000*(6*(a.uq8 D v).uf3 339828630)<=3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.qCN D v hj
theorem uDPz (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.uq8 D v).wdp k=12100):
 2500000*(6*(a.uq8 D v).uf3 339828630)+
  (3*(339828630+1)*0x7757a1eca2a0+2500000*12099*12100*12101)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.uq8 D v).wdp j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.qCN D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 12100 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDP7 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.uq8 D v).wdp k=18000):
 2500000*(6*(a.uq8 D v).uf3 339828630)+
  (3*(339828630+1)*0xad37c29ee600+2500000*17999*18000*18001)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.uq8 D v).wdp j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.qCN D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18000 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPr (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.uq8 D (some (x i))).uf3 339828630)+0xf57a346c28654a1eda0<=
  3*(339828630+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.uq8 D v).wdp k) 339828630))+0xf57a346c28654a1eda0<=
      3*(339828630+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.uq8 D (some (x i))).wdp [y D i]) 339828630))+_<=_
  rw[a.uA8p hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-10000)=b-2000:=by change scale (a.d.wt k-10000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6100 339828630 (by decide)
   rw[show (8100:ℕ)-2000=6100 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2000=6101+q by omega]
   have h1:=xs5 (6101+q) 339828630
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.uq8 D v).wdp j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.qCN D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev zGh (v:Option L):uc7:=(b.d v).uq8 D v
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
def us1 (M:Finset L):b.zkb M->Center L:=
 Sum.elim (fun z=>(b.zGh z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 9150)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVU (M:Finset L):
 ug2.wk0 339828630 (b.us1 f h u₀ u₁ M)=
   (∑v∈places M,(b.zGh v).uf3 339828630)+
   Z₀.card*Fintype.card (TriangleT 9150 339828630)+
   ucL D t*Fintype.card (TriangleT 20000 339828630):=by
 rw[ug2.wk0,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.us1 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.zGh x.val).wdp y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us1 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=9150:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.us1 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.zGh x_1.val).wdp x_2.val) 339828630))=
   ∑v∈places M,(b.zGh v).uf3 339828630:=by
  rw[<-Finset.sum_coe_sort (places M) (fun v=>(b.zGh v).uf3 339828630)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.zGh i.val).wdp k) 339828630))
 rw[hL]
include w
theorem uDJ4 (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈places M,(b.zGh v).uf3 339828630))+
  (3*(339828630+1)*0x7757a1eca2a0+2500000*12099*12100*12101)*(regular D).card+
  (3*(339828630+1)*0xad37c29ee600+2500000*17999*18000*18001)*D.n3+
  0xf57a346c28654a1eda0*(ugf D t).card <=
  3*(339828630+1)*100050*b.funds M:=by
 let Creg:=3*(339828630+1)*0x7757a1eca2a0+2500000*12099*12100*12101
 let C3:=3*(339828630+1)*0xad37c29ee600+2500000*17999*18000*18001
 let C1:ℕ:=0xf57a346c28654a1eda0
 let R1:=(ugf D t).image (fun i=>some (x i))
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR1:R1⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=wfr (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.zGh v).uf3 339828630))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[funds,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases live:v∈R1
 ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp live
  obtain ⟨hi1,ht⟩:=(Finset.mem_filter.mp hi).2
  have nv:some (x i)∉R:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have n3:some (x i)∉R3:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have yes:some (x i)∈R1:=Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp only[nv,n3,yes,ite_true,ite_false,Nat.add_zero]
  obtain ⟨hk,hw,_⟩:=(b.mark13 i ht).2 hi1
  exact (b.d _).uDPr D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).uDPz D (some (x i)) mi mw ((b.d (some (x i))).VTb (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear*-hk3;omega))).1 hk3
   exact (b.d (some (x i))).uDP7 D (some (x i)) mi mw ((b.d (some (x i))).VTb (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).Vlm D v
theorem uC9F (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3) (zn:Z₀.card=D.n0)
 (a:ziQ (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=jN8 (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.wk0 B.T (b.us1 f h u₀ u₁ M)+
  Fintype.card (we8 2790 (B.W+339828630*r.natDegree+17180*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC5 a (wvs D)
 dsimp only[jN8]
 rw[b.uBVU,zn]
 have sv:=b.uDJ4 w cl kcap
 have htn:=uk8 9150 339828630 (by decide)
 have htj:=uk8 20000 339828630 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 9150 339828630))+D.n0*((9150-1)*9150*(9150+1))=D.n0*(3*9150*(9150+1)*(339828630+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 9150 339828630))+D.n0*((9150-1)*9150*(9150+1))
      = D.n0*(6*Fintype.card (TriangleT 9150 339828630)+(9150-1)*9150*(9150+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 339828630))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(339828630+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 339828630))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 339828630)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO1
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.us1 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).VTb (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us1,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,zGh,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOt
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us1 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 18000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).VTb (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us1,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,zGh,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOl
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,2050<=k/\∃j,b.us1 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.zGh (some (x i))).wdp [y D i],by rw[zGh,uc7.uA8p _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us1,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOd (i:I) (hi:i∈Z₀):
 ∃j,b.us1 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 9150:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCO9 (i:I) (hi:i∈J60 D t):
 ∃j,b.us1 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8c (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.zGh v).credit i
theorem uDHo (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U):
 b.reward M i <= b.u8c M i + 10000*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 10000 else 0)<=10000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward u8c
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.jMJ D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.mark j inR
   have p:=bd i hi
   change (b.d (some (x j))).scored i [y D j] at sc
   rw[uc7.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:wks D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact ((b.mark13 j (a.clear j (by omega))).1 three).2.2 i hi sc
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.jMJ D v k/\d.scored i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[wfr (Option.some.inj (hu.symm.trans hl))]
 have lim:10000*Uv.card<=(if v∈V then 10000 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 10000,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.scored i k then uc7.u0h d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0h
 by_cases sc:d.scored i k<;>by_cases goal:uc7.jMJ D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split)<;>omega
def u5g (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.zGh none).ugd i
 | some v=>(b.zGh (some v)).ugd i+ukJ T 9150 v+ukJ (J60 D t) 20000 v
theorem uCTK (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5g T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.zGh (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5g,uc7.ugd,uc7.wmR,d,ukJ,no] at h
theorem uBTB (M:Finset L)
 (h:ziQ (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.funds M:=by
  unfold funds
  rw[wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=uCHS h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjE (T:Finset I) (i:K):
 b.u8c M i+5*(9150*T.card+20000*ucL D t)<=
  5*(b.u5g T i none+∑v∈M,b.u5g T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.zGh v).ws9 i)
 rw[<-Finset.mul_sum,wg4 M (fun v=>(b.zGh v).ugd i)] at z
 change b.u8c M i<=_ at z
 simp only[u5g,Finset.sum_add_distrib,u47 _ w.grid]
 change _<=5*((b.zGh none).ugd i+
   ((∑v∈M,(b.zGh (some v)).ugd i)+9150*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
abbrev zgy (M:Finset L):=jN8 (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B-> L}
theorem uBAc
 (p:b.wib f h u₀ u₁ M i z A T)
 (check:Meets (b.us1 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5g T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.zGh v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.zGh v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5g,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.uBPy _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.zGh (some (x m))).ugd i=0:=by
    apply uc7.uBPy
    rw[dry]
    exact uc7.blank.wl6 (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhL (N:Motion L (b.zgy M)) (m:N.m=2790)
 (p:b.wib f h u₀ u₁ M i z A T)
 {c:Col (b.zgy M)-> L}
 (check:Meets (b.us1 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.zgy M).W<b.u8c M i+5*(9150*T.card+20000*ucL D t+2790*G.natDegree)):
 wer c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5g T i)
  (fun x hx e=>ex x (b.uCTK T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAc f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAc f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjE w T i
 rw[m]
 omega
end
section
def VHX (M:Finset L):Prop:=
 ziQ (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGb (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:za8 D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476820<=good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.VHX M/\5*(b.zgy M).W<b.u8c M i+5*(9150*l+20000*ucL D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.zcJ w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBlo (a:=(S i).natDegree) ps wf (wvs D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[wkd,cover] at er
 unfold N47.H at er
 have sw:=b.uDHo (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def FVt (q:ℕ):CapWitness:=
 ⟨true,1231,10117648144,136,106,428139,12643557046,(if q=1 then 22759108038 else 39197527137),0,0⟩
theorem uBkY {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (disj:Disjoint z0 z1)
 (h:W+2950*z0.card+10050*z1.card<=12100*1476820+322168000)
 (k0:∀i∈z0,9150<=v i) (k1:∀i∈z1,2050<=v i) (k2:∀i:I,i∉z0->i∉z1->12100<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6050:ℤ)*((T.card:ℤ)-1476820)<=322168000:=by
 have lb (i:I):12100<=v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 10050 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)<=2950*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 10050 else 0)<=10050*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 10050 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem FQu {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K-> K[X]} {Az:K->Finset I}
 (ok:b.VHX M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=17180)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*339828630)
 (wt:ubm Q wY<=(b.zgy M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,9150<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,2050<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->12100<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have sz:ubm Q wY<=21500000000:=wt.trans (uBYJ ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+2950*z0.card+10050*(ugf D t).card<=12100*1476820+322168000:=by
  rw[z0c]
  change ubm Q wY<=uuc _ _ _ _ _ _ at wt
  clear*-wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 6050 17180 (q*339828630) 21500000000 322168000
   (FVt q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkY (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" =>Polynomial.X
section
def uud (F n j r reg n3:ℕ):ℕ:=
 (5930383372*0xe8d4a51000+1249017*F+0xbe25442d1e780*n+
  0x3089015ec43100*j+0xdd0830e83080*r-
  0x3c0f26177ed00*reg-0x772f0b288c580*n3)/0xe8d4a51000
def Ffc (F n j r reg n3:ℕ):Box:=⟨1048575,uud F n j r reg n3,16020,340000000,by decide⟩
structure zjh (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 motion:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:uud F n j r reg n3+2950*n+6000*(n1-j)<=11284*1476820+321870720
theorem uBYK {F n j r k reg n3 n1:ℕ} (h:zjh F n j r k reg n3 n1):uud F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAht (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=uud F n j r reg n3
 0xe8d4a51000*L+0x3c0f26177ed00*reg+0x772f0b288c580*n3 <=
   5930383372*0xe8d4a51000+1249017*F+0xbe25442d1e780*n+
   0x3089015ec43100*j+0xdd0830e83080*r/\
 5930383372*0xe8d4a51000+1249017*F+0xbe25442d1e780*n+
   0x3089015ec43100*j+0xdd0830e83080*r <
   0xe8d4a51000*(L+1)+0x3c0f26177ed00*reg+0x772f0b288c580*n3:=by
 dsimp only
 set S:=5930383372*0xe8d4a51000+1249017*F+0xbe25442d1e780*n+
   0x3089015ec43100*j+0xdd0830e83080*r
 have hs:0x3c0f26177ed00*reg+0x772f0b288c580*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-0x3c0f26177ed00*reg-0x772f0b288c580*n3+0x3c0f26177ed00*reg+0x772f0b288c580*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-0x3c0f26177ed00*reg-0x772f0b288c580*n3) 0xe8d4a51000
 have hd2:=Nat.lt_div_mul_add (a:=S-0x3c0f26177ed00*reg-0x772f0b288c580*n3) (b:=0xe8d4a51000) (by decide)
 unfold uud
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHT {F n j r k reg n3 n1:ℕ} (h:zjh F n j r k reg n3 n1):
 F<=0x31bced02db0000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAht F n j r reg n3 many).2
 omega
theorem uCC6 {F n j r k reg n3 n1 A:ℕ} (h:zjh F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    0x145dd713fc9a04a26e60*(n1-j)+
    (3*(340000000+1)*0xa2bae95860a0+2500000*11283*11284*11285)*reg+
    (3*(340000000+1)*0xee7fbd0cf400+2500000*17183*17184*17185)*n3 <=
    3*(340000000+1)*100050*F+
    2500000*((3*(340000000+1)*8334*8335-8333*8334*8335)*n+
             (3*(340000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (we8 2790 (uud F n j r reg n3+340000000*r+16020*k) 1048575)<
 Fintype.card (Col (Ffc F n j r reg n3)):=by
 have c:=columns (Ffc F n j r reg n3)
 simp only[Ffc] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=uAht F n j r reg n3 h56
 have hcap:1048575*2790<=uud F n j r reg n3+340000000*r+16020*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2790 (uud F n j r reg n3+340000000*r+16020*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable {i:ℕ}
section
open ug2
section
theorem uBlp {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:uAZM ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:q<=dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+26420*1476820+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+26420*(l+j)) (degree:db<=g+a):
 zjh F n j db (db+dt+ix) reg v m/\
 5*uud F n j db reg v<E+5*(8334*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain ⟨hlo,_⟩:=uAht F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(0xe8d4a51000:ℤ)*(uud F n j db reg v:ℤ)+0x3c0f26177ed00*reg+0x772f0b288c580*v <=
   5930383372*0xe8d4a51000+1249017*F+0xbe25442d1e780*n+
   0x3089015ec43100*j+0xdd0830e83080*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uud F n j db reg v:ℤ)+2950*n+6000*((m-j:ℕ):ℤ)<=11284*1476820+321870720:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+26420*1476820+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+26420*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)<=dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uud F n j db reg v:ℤ)<E+5*(8334*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def jMO (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def u0i (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if jMO D v k/\24080<=a.d.wt k then a.d.wt k-14080 else a.d.wt k
def uq9 (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0i a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0i
    split<;>omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem uA8a (D:ubN) (v:Option L) (k:List L):
 (a.uq9 D v).d.wt k <= a.d.wt k:=by
 change u0i a D v k<=a.d.wt k
 unfold u0i
 split<;>omega
theorem uCW3 (D:ubN) (v:Option L) (k:List L):
 (a.uq9 D v).wdp k <= a.wdp k:=by
 have h:=a.uA8a D v k
 unfold wdp scale
 omega
theorem uBPz (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.uq9 D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.wmR i) fun k _=>a.uCW3 D v k
theorem VMt {i:I} (hi:D.k i=2\/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:24080<=t):
 (a.uq9 D (some (x i))).wdp [y D i]=scale (t-14080):=by
 have h:jMO D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0i a D (some (x i)) [y D i])=_
 rw[u0i,hw,ite_eq_left ⟨h,ht⟩]
theorem uA8q {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.uq9 D (some (x i))).wdp [y D i]=scale (a.d.wt [y D i]-14080):=by
 have h:jMO D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0i a D (some (x i)) [y D i])=_
 rw[u0i,ite_eq_left ⟨h,by omega⟩]
theorem qDN (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT ((a.uq9 D v).wdp k) 340000000))<=3*(340000000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.uq9 D v).wmp 340000000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8a D v k) _))
theorem FIf (D:ubN) (v:Option L):
 2500000*(6*(a.uq9 D v).uf3 340000000)<=3*(340000000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.qDN D v hj
theorem uDP0 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.uq9 D v).wdp k=11284):
 2500000*(6*(a.uq9 D v).uf3 340000000)+
  (3*(340000000+1)*0xa2bae95860a0+2500000*11283*11284*11285)<=
  3*(340000000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.uq9 D v).wdp j) 340000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.qDN D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 11284 340000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDP8 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.uq9 D v).wdp k=17184):
 2500000*(6*(a.uq9 D v).uf3 340000000)+
  (3*(340000000+1)*0xee7fbd0cf400+2500000*17183*17184*17185)<=
  3*(340000000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.uq9 D v).wdp j) 340000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.qDN D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 17184 340000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPs (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.uq9 D (some (x i))).uf3 340000000)+0x145dd713fc9a04a26e60<=
  3*(340000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.uq9 D v).wdp k) 340000000))+0x145dd713fc9a04a26e60<=
      3*(340000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.uq9 D (some (x i))).wdp [y D i]) 340000000))+_<=_
  rw[a.uA8q hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-14080)=b-2816:=by change scale (a.d.wt k-14080)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 5284 340000000 (by decide)
   rw[show (8100:ℕ)-2816=5284 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2816=5285+q by omega]
   have h1:=xs5 (5285+q) 340000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.uq9 D v).wdp j) 340000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.qDN D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev zGn (v:Option L):uc7:=(b.d v).uq9 D v
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
def us2 (M:Finset L):b.zkb M->Center L:=
 Sum.elim (fun z=>(b.zGn z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 8334)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVV (M:Finset L):
 ug2.wk0 340000000 (b.us2 f h u₀ u₁ M)=
   (∑v∈places M,(b.zGn v).uf3 340000000)+
   Z₀.card*Fintype.card (TriangleT 8334 340000000)+
   ucL D t*Fintype.card (TriangleT 20000 340000000):=by
 rw[ug2.wk0,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.us2 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.zGn x.val).wdp y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us2 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=8334:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.us2 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.zGn x_1.val).wdp x_2.val) 340000000))=
   ∑v∈places M,(b.zGn v).uf3 340000000:=by
  rw[<-Finset.sum_coe_sort (places M) (fun v=>(b.zGn v).uf3 340000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.zGn i.val).wdp k) 340000000))
 rw[hL]
include w
theorem uDJ5 (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈places M,(b.zGn v).uf3 340000000))+
  (3*(340000000+1)*0xa2bae95860a0+2500000*11283*11284*11285)*(regular D).card+
  (3*(340000000+1)*0xee7fbd0cf400+2500000*17183*17184*17185)*D.n3+
  0x145dd713fc9a04a26e60*(ugf D t).card <=
  3*(340000000+1)*100050*b.funds M:=by
 let Creg:=3*(340000000+1)*0xa2bae95860a0+2500000*11283*11284*11285
 let C3:=3*(340000000+1)*0xee7fbd0cf400+2500000*17183*17184*17185
 let C1:ℕ:=0x145dd713fc9a04a26e60
 let R1:=(ugf D t).image (fun i=>some (x i))
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR1:R1⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=wfr (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.zGn v).uf3 340000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[funds,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases live:v∈R1
 ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp live
  obtain ⟨hi1,ht⟩:=(Finset.mem_filter.mp hi).2
  have nv:some (x i)∉R:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have n3:some (x i)∉R3:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have yes:some (x i)∈R1:=Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp only[nv,n3,yes,ite_true,ite_false,Nat.add_zero]
  obtain ⟨hk,hw,_⟩:=(b.mark13 i ht).2 hi1
  exact (b.d _).uDPs D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).uDP0 D (some (x i)) mi mw ((b.d (some (x i))).VMt (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear*-hk3;omega))).1 hk3
   exact (b.d (some (x i))).uDP8 D (some (x i)) mi mw ((b.d (some (x i))).VMt (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).FIf D v
theorem uC9G (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3) (zn:Z₀.card=D.n0)
 (a:zjh (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=Ffc (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.wk0 B.T (b.us2 f h u₀ u₁ M)+
  Fintype.card (we8 2790 (B.W+340000000*r.natDegree+16020*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC6 a (wvs D)
 dsimp only[Ffc]
 rw[b.uBVV,zn]
 have sv:=b.uDJ5 w cl kcap
 have htn:=uk8 8334 340000000 (by decide)
 have htj:=uk8 20000 340000000 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 8334 340000000))+D.n0*((8334-1)*8334*(8334+1))=D.n0*(3*8334*(8334+1)*(340000000+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 8334 340000000))+D.n0*((8334-1)*8334*(8334+1))
      = D.n0*(6*Fintype.card (TriangleT 8334 340000000)+(8334-1)*8334*(8334+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 340000000))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(340000000+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 340000000))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 340000000)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO2
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.us2 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 11284:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).VMt (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us2,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,zGn,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOu
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us2 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 17184:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).VMt (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us2,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,zGn,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOm
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,5284<=k/\∃j,b.us2 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.zGn (some (x i))).wdp [y D i],by rw[zGn,uc7.uA8q _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us2,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOe (i:I) (hi:i∈Z₀):
 ∃j,b.us2 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 8334:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPA (i:I) (hi:i∈J60 D t):
 ∃j,b.us2 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8d (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.zGn v).credit i
theorem uDHp (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U):
 b.reward M i <= b.u8d M i + 14080*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 14080 else 0)<=14080*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward u8d
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.jMO D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.mark j inR
   have p:=bd i hi
   change (b.d (some (x j))).scored i [y D j] at sc
   rw[uc7.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:wks D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact ((b.mark13 j (a.clear j (by omega))).1 three).2.2 i hi sc
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.jMO D v k/\d.scored i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[wfr (Option.some.inj (hu.symm.trans hl))]
 have lim:14080*Uv.card<=(if v∈V then 14080 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 14080,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.scored i k then uc7.u0i d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0i
 by_cases sc:d.scored i k<;>by_cases goal:uc7.jMO D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split)<;>omega
def u5h (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.zGn none).ugd i
 | some v=>(b.zGn (some v)).ugd i+ukJ T 8334 v+ukJ (J60 D t) 20000 v
theorem uCTL (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5h T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.zGn (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5h,uc7.ugd,uc7.wmR,d,ukJ,no] at h
theorem uBTC (M:Finset L)
 (h:zjh (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.funds M:=by
  unfold funds
  rw[wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=uCHT h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjF (T:Finset I) (i:K):
 b.u8d M i+5*(8334*T.card+20000*ucL D t)<=
  5*(b.u5h T i none+∑v∈M,b.u5h T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.zGn v).ws9 i)
 rw[<-Finset.mul_sum,wg4 M (fun v=>(b.zGn v).ugd i)] at z
 change b.u8d M i<=_ at z
 simp only[u5h,Finset.sum_add_distrib,u47 _ w.grid]
 change _<=5*((b.zGn none).ugd i+
   ((∑v∈M,(b.zGn (some v)).ugd i)+8334*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
abbrev zgD (M:Finset L):=Ffc (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B-> L}
theorem uBAd
 (p:b.wib f h u₀ u₁ M i z A T)
 (check:Meets (b.us2 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5h T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.zGn v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.zGn v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5h,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.uBPz _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.zGn (some (x m))).ugd i=0:=by
    apply uc7.uBPz
    rw[dry]
    exact uc7.blank.wl6 (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhM (N:Motion L (b.zgD M)) (m:N.m=2790)
 (p:b.wib f h u₀ u₁ M i z A T)
 {c:Col (b.zgD M)-> L}
 (check:Meets (b.us2 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.zgD M).W<b.u8d M i+5*(8334*T.card+20000*ucL D t+2790*G.natDegree)):
 wer c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5h T i)
  (fun x hx e=>ex x (b.uCTL T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAd f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAd f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjF w T i
 rw[m]
 omega
end
section
def VGn (M:Finset L):Prop:=
 zjh (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGc (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:zba D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476820<=good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.VGn M/\5*(b.zgD M).W<b.u8d M i+5*(8334*l+20000*ucL D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.zcJ w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBlp (a:=(S i).natDegree) ps wf (wvs D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[wkd,cover] at er
 unfold N47.H at er
 have sw:=b.uDHp (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def FRh (q:ℕ):CapWitness:=
 ⟨true,1227,10268657817,134,106,428139,12631907720,(if q=1 then 22898468385 else 39482072494),0,0⟩
theorem uBkZ {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (disj:Disjoint z0 z1)
 (h:W+2950*z0.card+6000*z1.card<=11284*1476820+321870720)
 (k0:∀i∈z0,8334<=v i) (k1:∀i∈z1,5284<=v i) (k2:∀i:I,i∉z0->i∉z1->11284<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5642:ℤ)*((T.card:ℤ)-1476820)<=321870720:=by
 have lb (i:I):11284<=v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)<=2950*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem Vrm {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K-> K[X]} {Az:K->Finset I}
 (ok:b.VGn M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=16020)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*340000000)
 (wt:ubm Q wY<=(b.zgD M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,8334<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,5284<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->11284<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have sz:ubm Q wY<=21500000000:=wt.trans (uBYK ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+2950*z0.card+6000*(ugf D t).card<=11284*1476820+321870720:=by
  rw[z0c]
  change ubm Q wY<=uud _ _ _ _ _ _ at wt
  clear*-wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 5642 16020 (q*340000000) 21500000000 321870720
   (FRh q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkZ (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" =>Polynomial.X
section
def uue (F n j r reg n3:ℕ):ℕ:=
 (9178140146*0xe8d4a51000+1061513*F+0xb3f0885bf1d00*n+
  0x26e36f409e5c00*j+0xbbd9b3de7d00*r-
  0xef7774386680*reg-523208080000000*n3)/0xe8d4a51000
def jXs (F n j r reg n3:ℕ):Box:=⟨1048575,uue F n j r reg n3,18850,340000000,by decide⟩
structure zjK (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 motion:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:uue F n j r reg n3+2950*n+6000*(n1-j)<=13278*1476820+322030240
theorem uBYL {F n j r k reg n3 n1:ℕ} (h:zjK F n j r k reg n3 n1):uue F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhu (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=uue F n j r reg n3
 0xe8d4a51000*L+0xef7774386680*reg+523208080000000*n3 <=
   9178140146*0xe8d4a51000+1061513*F+0xb3f0885bf1d00*n+
   0x26e36f409e5c00*j+0xbbd9b3de7d00*r/\
 9178140146*0xe8d4a51000+1061513*F+0xb3f0885bf1d00*n+
   0x26e36f409e5c00*j+0xbbd9b3de7d00*r <
   0xe8d4a51000*(L+1)+0xef7774386680*reg+523208080000000*n3:=by
 dsimp only
 set S:=9178140146*0xe8d4a51000+1061513*F+0xb3f0885bf1d00*n+
   0x26e36f409e5c00*j+0xbbd9b3de7d00*r
 have hs:0xef7774386680*reg+523208080000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-0xef7774386680*reg-523208080000000*n3+0xef7774386680*reg+523208080000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-0xef7774386680*reg-523208080000000*n3) 0xe8d4a51000
 have hd2:=Nat.lt_div_mul_add (a:=S-0xef7774386680*reg-523208080000000*n3) (b:=0xe8d4a51000) (by decide)
 unfold uue
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHU {F n j r k reg n3 n1:ℕ} (h:zjK F n j r k reg n3 n1):
 F<=0x31bced02db0000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhu F n j r reg n3 many).2
 omega
theorem uCC7 {F n j r k reg n3 n1 A:ℕ} (h:zjK F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    0x6d6faee0252f6e932e0*(n1-j)+
    (3*(340000000+1)*56477107500000+2500000*13277*13278*13279)*reg+
    (3*(340000000+1)*80962845000000+2500000*19177*19178*19179)*n3 <=
    3*(340000000+1)*100050*F+
    2500000*((3*(340000000+1)*10328*10329-10327*10328*10329)*n+
             (3*(340000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (we8 2790 (uue F n j r reg n3+340000000*r+18850*k) 1048575)<
 Fintype.card (Col (jXs F n j r reg n3)):=by
 have c:=columns (jXs F n j r reg n3)
 simp only[jXs] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=uAhu F n j r reg n3 h56
 have hcap:1048575*2790<=uue F n j r reg n3+340000000*r+18850*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2790 (uue F n j r reg n3+340000000*r+18850*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable {i:ℕ}
section
open ug2
section
theorem uBlq {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:uAZN ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:q<=dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+36390*1476820+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+36390*(l+j)) (degree:db<=g+a):
 zjK F n j db (db+dt+ix) reg v m/\
 5*uue F n j db reg v<E+5*(10328*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain ⟨hlo,_⟩:=uAhu F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(0xe8d4a51000:ℤ)*(uue F n j db reg v:ℤ)+0xef7774386680*reg+523208080000000*v <=
   9178140146*0xe8d4a51000+1061513*F+0xb3f0885bf1d00*n+
   0x26e36f409e5c00*j+0xbbd9b3de7d00*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uue F n j db reg v:ℤ)+2950*n+6000*((m-j:ℕ):ℤ)<=13278*1476820+322030240:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+36390*1476820+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+36390*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)<=dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uue F n j db reg v:ℤ)<E+5*(10328*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def jTF (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def u0j (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if jTF D v k/\14110<=a.d.wt k then a.d.wt k-4110 else a.d.wt k
def urA (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0j a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0j
    split<;>omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem uA8b (D:ubN) (v:Option L) (k:List L):
 (a.urA D v).d.wt k <= a.d.wt k:=by
 change u0j a D v k<=a.d.wt k
 unfold u0j
 split<;>omega
theorem uCW4 (D:ubN) (v:Option L) (k:List L):
 (a.urA D v).wdp k <= a.wdp k:=by
 have h:=a.uA8b D v k
 unfold wdp scale
 omega
theorem uBP0 (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.urA D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.wmR i) fun k _=>a.uCW4 D v k
theorem XjN {i:I} (hi:D.k i=2\/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:14110<=t):
 (a.urA D (some (x i))).wdp [y D i]=scale (t-4110):=by
 have h:jTF D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0j a D (some (x i)) [y D i])=_
 rw[u0j,hw,ite_eq_left ⟨h,ht⟩]
theorem uA8r {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.urA D (some (x i))).wdp [y D i]=scale (a.d.wt [y D i]-4110):=by
 have h:jTF D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0j a D (some (x i)) [y D i])=_
 rw[u0j,ite_eq_left ⟨h,by omega⟩]
theorem qBD (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT ((a.urA D v).wdp k) 340000000))<=3*(340000000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.urA D v).wmp 340000000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8b D v k) _))
theorem Fpm (D:ubN) (v:Option L):
 2500000*(6*(a.urA D v).uf3 340000000)<=3*(340000000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.qBD D v hj
theorem uDP1 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.urA D v).wdp k=13278):
 2500000*(6*(a.urA D v).uf3 340000000)+
  (3*(340000000+1)*56477107500000+2500000*13277*13278*13279)<=
  3*(340000000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urA D v).wdp j) 340000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.qBD D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 13278 340000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDP9 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.urA D v).wdp k=19178):
 2500000*(6*(a.urA D v).uf3 340000000)+
  (3*(340000000+1)*80962845000000+2500000*19177*19178*19179)<=
  3*(340000000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urA D v).wdp j) 340000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.qBD D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 19178 340000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPt (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.urA D (some (x i))).uf3 340000000)+0x6d6faee0252f6e932e0<=
  3*(340000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.urA D v).wdp k) 340000000))+0x6d6faee0252f6e932e0<=
      3*(340000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.urA D (some (x i))).wdp [y D i]) 340000000))+_<=_
  rw[a.uA8r hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-4110)=b-822:=by change scale (a.d.wt k-4110)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 7278 340000000 (by decide)
   rw[show (8100:ℕ)-822=7278 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-822=7279+q by omega]
   have h1:=xs5 (7279+q) 340000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urA D v).wdp j) 340000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.qBD D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev zGR (v:Option L):uc7:=(b.d v).urA D v
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
def us3 (M:Finset L):b.zkb M->Center L:=
 Sum.elim (fun z=>(b.zGR z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10328)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVW (M:Finset L):
 ug2.wk0 340000000 (b.us3 f h u₀ u₁ M)=
   (∑v∈places M,(b.zGR v).uf3 340000000)+
   Z₀.card*Fintype.card (TriangleT 10328 340000000)+
   ucL D t*Fintype.card (TriangleT 20000 340000000):=by
 rw[ug2.wk0,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.us3 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.zGR x.val).wdp y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us3 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10328:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.us3 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.zGR x_1.val).wdp x_2.val) 340000000))=
   ∑v∈places M,(b.zGR v).uf3 340000000:=by
  rw[<-Finset.sum_coe_sort (places M) (fun v=>(b.zGR v).uf3 340000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.zGR i.val).wdp k) 340000000))
 rw[hL]
include w
theorem uDJ6 (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈places M,(b.zGR v).uf3 340000000))+
  (3*(340000000+1)*56477107500000+2500000*13277*13278*13279)*(regular D).card+
  (3*(340000000+1)*80962845000000+2500000*19177*19178*19179)*D.n3+
  0x6d6faee0252f6e932e0*(ugf D t).card <=
  3*(340000000+1)*100050*b.funds M:=by
 let Creg:=3*(340000000+1)*56477107500000+2500000*13277*13278*13279
 let C3:=3*(340000000+1)*80962845000000+2500000*19177*19178*19179
 let C1:ℕ:=0x6d6faee0252f6e932e0
 let R1:=(ugf D t).image (fun i=>some (x i))
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR1:R1⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=wfr (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.zGR v).uf3 340000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[funds,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases live:v∈R1
 ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp live
  obtain ⟨hi1,ht⟩:=(Finset.mem_filter.mp hi).2
  have nv:some (x i)∉R:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have n3:some (x i)∉R3:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have yes:some (x i)∈R1:=Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp only[nv,n3,yes,ite_true,ite_false,Nat.add_zero]
  obtain ⟨hk,hw,_⟩:=(b.mark13 i ht).2 hi1
  exact (b.d _).uDPt D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).uDP1 D (some (x i)) mi mw ((b.d (some (x i))).XjN (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear*-hk3;omega))).1 hk3
   exact (b.d (some (x i))).uDP9 D (some (x i)) mi mw ((b.d (some (x i))).XjN (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).Fpm D v
theorem uC9H (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3) (zn:Z₀.card=D.n0)
 (a:zjK (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=jXs (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.wk0 B.T (b.us3 f h u₀ u₁ M)+
  Fintype.card (we8 2790 (B.W+340000000*r.natDegree+18850*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC7 a (wvs D)
 dsimp only[jXs]
 rw[b.uBVW,zn]
 have sv:=b.uDJ6 w cl kcap
 have htn:=uk8 10328 340000000 (by decide)
 have htj:=uk8 20000 340000000 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 10328 340000000))+D.n0*((10328-1)*10328*(10328+1))=D.n0*(3*10328*(10328+1)*(340000000+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 10328 340000000))+D.n0*((10328-1)*10328*(10328+1))
      = D.n0*(6*Fintype.card (TriangleT 10328 340000000)+(10328-1)*10328*(10328+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 340000000))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(340000000+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 340000000))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 340000000)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO3
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.us3 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 13278:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).XjN (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us3,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,zGR,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOv
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us3 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 19178:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).XjN (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us3,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,zGR,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOn
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,7278<=k/\∃j,b.us3 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.zGR (some (x i))).wdp [y D i],by rw[zGR,uc7.uA8r _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us3,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOf (i:I) (hi:i∈Z₀):
 ∃j,b.us3 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 10328:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPB (i:I) (hi:i∈J60 D t):
 ∃j,b.us3 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8e (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.zGR v).credit i
theorem uDHq (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U):
 b.reward M i <= b.u8e M i + 4110*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 4110 else 0)<=4110*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward u8e
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.jTF D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.mark j inR
   have p:=bd i hi
   change (b.d (some (x j))).scored i [y D j] at sc
   rw[uc7.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:wks D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact ((b.mark13 j (a.clear j (by omega))).1 three).2.2 i hi sc
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.jTF D v k/\d.scored i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[wfr (Option.some.inj (hu.symm.trans hl))]
 have lim:4110*Uv.card<=(if v∈V then 4110 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 4110,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.scored i k then uc7.u0j d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0j
 by_cases sc:d.scored i k<;>by_cases goal:uc7.jTF D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split)<;>omega
def u5i (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.zGR none).ugd i
 | some v=>(b.zGR (some v)).ugd i+ukJ T 10328 v+ukJ (J60 D t) 20000 v
theorem uCTM (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5i T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.zGR (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5i,uc7.ugd,uc7.wmR,d,ukJ,no] at h
theorem uBTD (M:Finset L)
 (h:zjK (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.funds M:=by
  unfold funds
  rw[wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=uCHU h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjG (T:Finset I) (i:K):
 b.u8e M i+5*(10328*T.card+20000*ucL D t)<=
  5*(b.u5i T i none+∑v∈M,b.u5i T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.zGR v).ws9 i)
 rw[<-Finset.mul_sum,wg4 M (fun v=>(b.zGR v).ugd i)] at z
 change b.u8e M i<=_ at z
 simp only[u5i,Finset.sum_add_distrib,u47 _ w.grid]
 change _<=5*((b.zGR none).ugd i+
   ((∑v∈M,(b.zGR (some v)).ugd i)+10328*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
abbrev zgz (M:Finset L):=jXs (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B-> L}
theorem uBAe
 (p:b.wib f h u₀ u₁ M i z A T)
 (check:Meets (b.us3 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5i T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.zGR v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.zGR v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5i,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.uBP0 _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.zGR (some (x m))).ugd i=0:=by
    apply uc7.uBP0
    rw[dry]
    exact uc7.blank.wl6 (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhN (N:Motion L (b.zgz M)) (m:N.m=2790)
 (p:b.wib f h u₀ u₁ M i z A T)
 {c:Col (b.zgz M)-> L}
 (check:Meets (b.us3 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.zgz M).W<b.u8e M i+5*(10328*T.card+20000*ucL D t+2790*G.natDegree)):
 wer c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5i T i)
  (fun x hx e=>ex x (b.uCTM T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAe f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAe f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjG w T i
 rw[m]
 omega
end
section
def Xkh (M:Finset L):Prop:=
 zjK (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGd (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:za2 D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476820<=good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.Xkh M/\5*(b.zgz M).W<b.u8e M i+5*(10328*l+20000*ucL D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.zcJ w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBlq (a:=(S i).natDegree) ps wf (wvs D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[wkd,cover] at er
 unfold N47.H at er
 have sw:=b.uDHq (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def FLK (q:ℕ):CapWitness:=
 ⟨true,1231,9555556580,144,107,428138,12638188245,(if q=1 then 22191647673 else 38065290807),0,0⟩
theorem uBka {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (disj:Disjoint z0 z1)
 (h:W+2950*z0.card+6000*z1.card<=13278*1476820+322030240)
 (k0:∀i∈z0,10328<=v i) (k1:∀i∈z1,7278<=v i) (k2:∀i:I,i∉z0->i∉z1->13278<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6639:ℤ)*((T.card:ℤ)-1476820)<=322030240:=by
 have lb (i:I):13278<=v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)<=2950*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem FRP {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K-> K[X]} {Az:K->Finset I}
 (ok:b.Xkh M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=18850)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*340000000)
 (wt:ubm Q wY<=(b.zgz M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10328<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,7278<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->13278<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have sz:ubm Q wY<=21500000000:=wt.trans (uBYL ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+2950*z0.card+6000*(ugf D t).card<=13278*1476820+322030240:=by
  rw[z0c]
  change ubm Q wY<=uue _ _ _ _ _ _ at wt
  clear*-wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 6639 18850 (q*340000000) 21500000000 322030240
   (FLK q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBka (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" =>Polynomial.X
section
def uug (F n j r reg n3:ℕ):ℕ:=
 (6465014764*0xe8d4a51000+1214152*F+0xeae54fed7f180*n+
  0x2eccd22551b380*j+43724030000000*r-
  909121730000000*reg-0x668ee04a9b580*n3)/0xe8d4a51000
def jKS (F n j r reg n3:ℕ):Box:=⟨1048575,uug F n j r reg n3,16480,380000000,by decide⟩
structure ziw (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 motion:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:uug F n j r reg n3+1508*n+6000*(n1-j)<=11608*1476820+285928640
theorem uBYN {F n j r k reg n3 n1:ℕ} (h:ziw F n j r k reg n3 n1):uug F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhw (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=uug F n j r reg n3
 0xe8d4a51000*L+909121730000000*reg+0x668ee04a9b580*n3 <=
   6465014764*0xe8d4a51000+1214152*F+0xeae54fed7f180*n+
   0x2eccd22551b380*j+43724030000000*r/\
 6465014764*0xe8d4a51000+1214152*F+0xeae54fed7f180*n+
   0x2eccd22551b380*j+43724030000000*r <
   0xe8d4a51000*(L+1)+909121730000000*reg+0x668ee04a9b580*n3:=by
 dsimp only
 set S:=6465014764*0xe8d4a51000+1214152*F+0xeae54fed7f180*n+
   0x2eccd22551b380*j+43724030000000*r
 have hs:909121730000000*reg+0x668ee04a9b580*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-909121730000000*reg-0x668ee04a9b580*n3+909121730000000*reg+0x668ee04a9b580*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-909121730000000*reg-0x668ee04a9b580*n3) 0xe8d4a51000
 have hd2:=Nat.lt_div_mul_add (a:=S-909121730000000*reg-0x668ee04a9b580*n3) (b:=0xe8d4a51000) (by decide)
 unfold uug
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHW {F n j r k reg n3 n1:ℕ} (h:ziw F n j r k reg n3 n1):
 F<=0x31bced02db0000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw F n j r reg n3 many).2
 omega
theorem uCC9 {F n j r k reg n3 n1 A:ℕ} (h:ziw F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    0x14a1f5025e86a3f94260*(n1-j)+
    (3*(380000000+1)*0x91dd74bf6420+2500000*11607*11608*11609)*reg+
    (3*(380000000+1)*0xd4f0e3421b80+2500000*17507*17508*17509)*n3 <=
    3*(380000000+1)*100050*F+
    2500000*((3*(380000000+1)*10100*10101-10099*10100*10101)*n+
             (3*(380000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (we8 1200 (uug F n j r reg n3+380000000*r+16480*k) 1048575)<
 Fintype.card (Col (jKS F n j r reg n3)):=by
 have c:=columns (jKS F n j r reg n3)
 simp only[jKS] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=uAhw F n j r reg n3 h56
 have hcap:1048575*1200<=uug F n j r reg n3+380000000*r+16480*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 1200 (uug F n j r reg n3+380000000*r+16480*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable {i:ℕ}
section
open ug2
section
theorem uBls {w n m v db dt du ix back j l g reg a h q F E boost:ℕ}
 (ps:uAZP ((w:ℤ)-5242874) n m v db dt du ix back j l g boost)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:50*q+boost<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+28040*1476820+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+28040*(l+j)) (degree:db<=g+a):
 ziw F n j db (db+dt+ix) reg v m/\
 5*uug F n j db reg v<E+5*(10100*l+20000*j+1200*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain ⟨hlo,_⟩:=uAhw F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(0xe8d4a51000:ℤ)*(uug F n j db reg v:ℤ)+909121730000000*reg+0x668ee04a9b580*v <=
   6465014764*0xe8d4a51000+1214152*F+0xeae54fed7f180*n+
   0x2eccd22551b380*j+43724030000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uug F n j db reg v:ℤ)+1508*n+6000*((m-j:ℕ):ℤ)<=11608*1476820+285928640:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+28040*1476820+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+28040*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+boost<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uug F n j db reg v:ℤ)<E+5*(10100*l+20000*j+1200*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg boost]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def jOz (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def u0l (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if jOz D v k/\22460<=a.d.wt k then a.d.wt k-12460 else a.d.wt k
def urC (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0l a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0l
    split<;>omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem uA8d (D:ubN) (v:Option L) (k:List L):
 (a.urC D v).d.wt k <= a.d.wt k:=by
 change u0l a D v k<=a.d.wt k
 unfold u0l
 split<;>omega
theorem uCW6 (D:ubN) (v:Option L) (k:List L):
 (a.urC D v).wdp k <= a.wdp k:=by
 have h:=a.uA8d D v k
 unfold wdp scale
 omega
theorem uBP2 (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.urC D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.wmR i) fun k _=>a.uCW6 D v k
theorem VKZ {i:I} (hi:D.k i=2\/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:22460<=t):
 (a.urC D (some (x i))).wdp [y D i]=scale (t-12460):=by
 have h:jOz D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0l a D (some (x i)) [y D i])=_
 rw[u0l,hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.urC D (some (x i))).wdp [y D i]=scale (a.d.wt [y D i]-12460):=by
 have h:jOz D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l a D (some (x i)) [y D i])=_
 rw[u0l,ite_eq_left ⟨h,by omega⟩]
theorem qBu (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT ((a.urC D v).wdp k) 380000000))<=3*(380000000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.urC D v).wmp 380000000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d D v k) _))
theorem Vu2 (D:ubN) (v:Option L):
 2500000*(6*(a.urC D v).uf3 380000000)<=3*(380000000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.qBu D v hj
theorem uDP3 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.urC D v).wdp k=11608):
 2500000*(6*(a.urC D v).uf3 380000000)+
  (3*(380000000+1)*0x91dd74bf6420+2500000*11607*11608*11609)<=
  3*(380000000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC D v).wdp j) 380000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.qBu D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 11608 380000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.urC D v).wdp k=17508):
 2500000*(6*(a.urC D v).uf3 380000000)+
  (3*(380000000+1)*0xd4f0e3421b80+2500000*17507*17508*17509)<=
  3*(380000000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC D v).wdp j) 380000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.qBu D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 17508 380000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPv (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.urC D (some (x i))).uf3 380000000)+0x14a1f5025e86a3f94260<=
  3*(380000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.urC D v).wdp k) 380000000))+0x14a1f5025e86a3f94260<=
      3*(380000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.urC D (some (x i))).wdp [y D i]) 380000000))+_<=_
  rw[a.uA8t hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-12460)=b-2492:=by change scale (a.d.wt k-12460)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 5608 380000000 (by decide)
   rw[show (8100:ℕ)-2492=5608 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2492=5609+q by omega]
   have h1:=xs5 (5609+q) 380000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC D v).wdp j) 380000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.qBu D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev zGF (v:Option L):uc7:=(b.d v).urC D v
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
def us5 (M:Finset L):b.zkb M->Center L:=
 Sum.elim (fun z=>(b.zGF z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10100)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY (M:Finset L):
 ug2.wk0 380000000 (b.us5 f h u₀ u₁ M)=
   (∑v∈places M,(b.zGF v).uf3 380000000)+
   Z₀.card*Fintype.card (TriangleT 10100 380000000)+
   ucL D t*Fintype.card (TriangleT 20000 380000000):=by
 rw[ug2.wk0,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.us5 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.zGF x.val).wdp y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us5 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10100:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.us5 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.zGF x_1.val).wdp x_2.val) 380000000))=
   ∑v∈places M,(b.zGF v).uf3 380000000:=by
  rw[<-Finset.sum_coe_sort (places M) (fun v=>(b.zGF v).uf3 380000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.zGF i.val).wdp k) 380000000))
 rw[hL]
include w
theorem uDJ8 (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈places M,(b.zGF v).uf3 380000000))+
  (3*(380000000+1)*0x91dd74bf6420+2500000*11607*11608*11609)*(regular D).card+
  (3*(380000000+1)*0xd4f0e3421b80+2500000*17507*17508*17509)*D.n3+
  0x14a1f5025e86a3f94260*(ugf D t).card <=
  3*(380000000+1)*100050*b.funds M:=by
 let Creg:=3*(380000000+1)*0x91dd74bf6420+2500000*11607*11608*11609
 let C3:=3*(380000000+1)*0xd4f0e3421b80+2500000*17507*17508*17509
 let C1:ℕ:=0x14a1f5025e86a3f94260
 let R1:=(ugf D t).image (fun i=>some (x i))
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR1:R1⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=wfr (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.zGF v).uf3 380000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[funds,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases live:v∈R1
 ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp live
  obtain ⟨hi1,ht⟩:=(Finset.mem_filter.mp hi).2
  have nv:some (x i)∉R:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have n3:some (x i)∉R3:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have yes:some (x i)∈R1:=Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp only[nv,n3,yes,ite_true,ite_false,Nat.add_zero]
  obtain ⟨hk,hw,_⟩:=(b.mark13 i ht).2 hi1
  exact (b.d _).uDPv D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).uDP3 D (some (x i)) mi mw ((b.d (some (x i))).VKZ (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear*-hk3;omega))).1 hk3
   exact (b.d (some (x i))).uDQB D (some (x i)) mi mw ((b.d (some (x i))).VKZ (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).Vu2 D v
theorem uC9J (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3) (zn:Z₀.card=D.n0)
 (a:ziw (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=jKS (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.wk0 B.T (b.us5 f h u₀ u₁ M)+
  Fintype.card (we8 1200 (B.W+380000000*r.natDegree+16480*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC9 a (wvs D)
 dsimp only[jKS]
 rw[b.uBVY,zn]
 have sv:=b.uDJ8 w cl kcap
 have htn:=uk8 10100 380000000 (by decide)
 have htj:=uk8 20000 380000000 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 10100 380000000))+D.n0*((10100-1)*10100*(10100+1))=D.n0*(3*10100*(10100+1)*(380000000+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 10100 380000000))+D.n0*((10100-1)*10100*(10100+1))
      = D.n0*(6*Fintype.card (TriangleT 10100 380000000)+(10100-1)*10100*(10100+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 380000000))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(380000000+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 380000000))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 380000000)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO5
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.us5 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 11608:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).VKZ (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us5,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,zGF,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us5 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 17508:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).VKZ (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us5,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,zGF,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,5608<=k/\∃j,b.us5 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.zGF (some (x i))).wdp [y D i],by rw[zGF,uc7.uA8t _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us5,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh (i:I) (hi:i∈Z₀):
 ∃j,b.us5 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 10100:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD (i:I) (hi:i∈J60 D t):
 ∃j,b.us5 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.zGF v).credit i
theorem uDHs (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U):
 b.reward M i <= b.u8g M i + 12460*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 12460 else 0)<=12460*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward u8g
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.jOz D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.mark j inR
   have p:=bd i hi
   change (b.d (some (x j))).scored i [y D j] at sc
   rw[uc7.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:wks D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact ((b.mark13 j (a.clear j (by omega))).1 three).2.2 i hi sc
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.jOz D v k/\d.scored i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[wfr (Option.some.inj (hu.symm.trans hl))]
 have lim:12460*Uv.card<=(if v∈V then 12460 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 12460,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.scored i k then uc7.u0l d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0l
 by_cases sc:d.scored i k<;>by_cases goal:uc7.jOz D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split)<;>omega
def u5k (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.zGF none).ugd i
 | some v=>(b.zGF (some v)).ugd i+ukJ T 10100 v+ukJ (J60 D t) 20000 v
theorem uCTO (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5k T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.zGF (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k,uc7.ugd,uc7.wmR,d,ukJ,no] at h
theorem uBTF (M:Finset L)
 (h:ziw (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.funds M:=by
  unfold funds
  rw[wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=uCHW h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjI (T:Finset I) (i:K):
 b.u8g M i+5*(10100*T.card+20000*ucL D t)<=
  5*(b.u5k T i none+∑v∈M,b.u5k T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.zGF v).ws9 i)
 rw[<-Finset.mul_sum,wg4 M (fun v=>(b.zGF v).ugd i)] at z
 change b.u8g M i<=_ at z
 simp only[u5k,Finset.sum_add_distrib,u47 _ w.grid]
 change _<=5*((b.zGF none).ugd i+
   ((∑v∈M,(b.zGF (some v)).ugd i)+10100*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
abbrev zgP (M:Finset L):=jKS (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B-> L}
theorem uBAg
 (p:b.wib f h u₀ u₁ M i z A T)
 (check:Meets (b.us5 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5k T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.zGF v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.zGF v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.uBP2 _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.zGF (some (x m))).ugd i=0:=by
    apply uc7.uBP2
    rw[dry]
    exact uc7.blank.wl6 (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP (N:Motion L (b.zgP M)) (m:N.m=1200)
 (p:b.wib f h u₀ u₁ M i z A T)
 {c:Col (b.zgP M)-> L}
 (check:Meets (b.us5 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.zgP M).W<b.u8g M i+5*(10100*T.card+20000*ucL D t+1200*G.natDegree)):
 wer c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5k T i)
  (fun x hx e=>ex x (b.uCTO T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI w T i
 rw[m]
 omega
end
section
def VPt (M:Finset L):Prop:=
 ziw (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:zbg D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476820<=good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.VPt M/\5*(b.zgP M).W<b.u8g M i+5*(10100*l+20000*ucL D t+1200*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.zcJ w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls (a:=(S i).natDegree) ps wf (wvs D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.Fbw a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[wkd,cover] at er
 unfold N47.H at er
 have sw:=b.uDHs (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def Fz0 (q:ℕ):CapWitness:=
 ⟨true,1093,10268657817,134,117,428128,11223756157,(if q=1 then 21490316822 else 37369845149),0,0⟩
theorem uBkc {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (disj:Disjoint z0 z1)
 (h:W+1508*z0.card+6000*z1.card<=11608*1476820+285928640)
 (k0:∀i∈z0,10100<=v i) (k1:∀i∈z1,5608<=v i) (k2:∀i:I,i∉z0->i∉z1->11608<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5804:ℤ)*((T.card:ℤ)-1476820)<=285928640:=by
 have lb (i:I):11608<=v i+(if i∈z0 then 1508 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 1508 else 0)<=1508*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 1508 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem Vcw {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K-> K[X]} {Az:K->Finset I}
 (ok:b.VPt M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=16480)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*380000000)
 (wt:ubm Q wY<=(b.zgP M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10100<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,5608<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->11608<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have sz:ubm Q wY<=21500000000:=wt.trans (uBYN ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+1508*z0.card+6000*(ugf D t).card<=11608*1476820+285928640:=by
  rw[z0c]
  change ubm Q wY<=uug _ _ _ _ _ _ at wt
  clear*-wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 5804 16480 (q*380000000) 21500000000 285928640
   (Fz0 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkc (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" =>Polynomial.X
section
def zeX (F n j r reg n3:ℕ):ℕ:=
 (7272214036*0xe8d4a51000+1164689*F+0xd9789fdb43d00*n+
  0x2c4c3b6ebe1000*j+0x69ed846e8080*r-
  700271560000000*reg-0x4f02ab6064700*n3)/0xe8d4a51000
def zAU (F n j r reg n3:ℕ):Box:=⟨1048575,zeX F n j r reg n3,17180,339828630,by decide⟩
structure wtE (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 motion:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:zeX F n j r reg n3+1950*n+6000*(n1-j)<=12100*1476820+322168000
theorem jst {F n j r k reg n3 n1:ℕ} (h:wtE F n j r k reg n3 n1):zeX F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem qwM (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=zeX F n j r reg n3
 0xe8d4a51000*L+700271560000000*reg+0x4f02ab6064700*n3 <=
   7272214036*0xe8d4a51000+1164689*F+0xd9789fdb43d00*n+
   0x2c4c3b6ebe1000*j+0x69ed846e8080*r/\
 7272214036*0xe8d4a51000+1164689*F+0xd9789fdb43d00*n+
   0x2c4c3b6ebe1000*j+0x69ed846e8080*r <
   0xe8d4a51000*(L+1)+700271560000000*reg+0x4f02ab6064700*n3:=by
 dsimp only
 set S:=7272214036*0xe8d4a51000+1164689*F+0xd9789fdb43d00*n+
   0x2c4c3b6ebe1000*j+0x69ed846e8080*r
 have hs:700271560000000*reg+0x4f02ab6064700*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-700271560000000*reg-0x4f02ab6064700*n3+700271560000000*reg+0x4f02ab6064700*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-700271560000000*reg-0x4f02ab6064700*n3) 0xe8d4a51000
 have hd2:=Nat.lt_div_mul_add (a:=S-700271560000000*reg-0x4f02ab6064700*n3) (b:=0xe8d4a51000) (by decide)
 unfold zeX
 constructor<;>linarith only[eq,hd1,hd2]
theorem jiB {F n j r k reg n3 n1:ℕ} (h:wtE F n j r k reg n3 n1):
 F<=0x31bced02db0000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(qwM F n j r reg n3 many).2
 omega
theorem jAK {F n j r k reg n3 n1 A:ℕ} (h:wtE F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    0xf57a346c28654a1eda0*(n1-j)+
    (3*(339828630+1)*0x7757a1eca2a0+2500000*12099*12100*12101)*reg+
    (3*(339828630+1)*0xad37c29ee600+2500000*17999*18000*18001)*n3 <=
    3*(339828630+1)*100050*F+
    2500000*((3*(339828630+1)*10150*10151-10149*10150*10151)*n+
             (3*(339828630+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (we8 2000 (zeX F n j r reg n3+339828630*r+17180*k) 1048575)<
 Fintype.card (Col (zAU F n j r reg n3)):=by
 have c:=columns (zAU F n j r reg n3)
 simp only[zAU] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=qwM F n j r reg n3 h56
 have hcap:1048575*2000<=zeX F n j r reg n3+339828630*r+17180*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2000 (zeX F n j r reg n3+339828630*r+17180*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable {i:ℕ}
section
open ug2
section
theorem jIJ {w n m v db dt du ix back j l g reg a h q F E boost:ℕ}
 (ps:qu5 ((w:ℤ)-5242874) n m v db dt du ix back j l g boost)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:50*q+boost<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+30500*1476820+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+30500*(l+j)) (degree:db<=g+a):
 wtE F n j db (db+dt+ix) reg v m/\
 5*zeX F n j db reg v<E+5*(10150*l+20000*j+2000*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain ⟨hlo,_⟩:=qwM F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(0xe8d4a51000:ℤ)*(zeX F n j db reg v:ℤ)+700271560000000*reg+0x4f02ab6064700*v <=
   7272214036*0xe8d4a51000+1164689*F+0xd9789fdb43d00*n+
   0x2c4c3b6ebe1000*j+0x69ed846e8080*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(zeX F n j db reg v:ℤ)+1950*n+6000*((m-j:ℕ):ℤ)<=12100*1476820+322168000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+30500*1476820+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+30500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+boost<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(zeX F n j db reg v:ℤ)<E+5*(10150*l+20000*j+2000*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg boost]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def zBb (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def zrn (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if zBb D v k/\20000<=a.d.wt k then a.d.wt k-10000 else a.d.wt k
def wvx (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,zrn a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold zrn
    split<;>omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem xfk (D:ubN) (v:Option L) (k:List L):
 (a.wvx D v).d.wt k <= a.d.wt k:=by
 change zrn a D v k<=a.d.wt k
 unfold zrn
 split<;>omega
theorem jou (D:ubN) (v:Option L) (k:List L):
 (a.wvx D v).wdp k <= a.wdp k:=by
 have h:=a.xfk D v k
 unfold wdp scale
 omega
theorem xbA (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.wvx D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.wmR i) fun k _=>a.jou D v k
theorem zZv {i:I} (hi:D.k i=2\/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:20000<=t):
 (a.wvx D (some (x i))).wdp [y D i]=scale (t-10000):=by
 have h:zBb D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (zrn a D (some (x i)) [y D i])=_
 rw[zrn,hw,ite_eq_left ⟨h,ht⟩]
theorem xjR {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.wvx D (some (x i))).wdp [y D i]=scale (a.d.wt [y D i]-10000):=by
 have h:zBb D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (zrn a D (some (x i)) [y D i])=_
 rw[zrn,ite_eq_left ⟨h,by omega⟩]
theorem zxw (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT ((a.wvx D v).wdp k) 339828630))<=3*(339828630+1)*100050*(a.d.wt k)^2:=by
 exact ((a.wvx D v).wmp 339828630 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.xfk D v k) _))
theorem xab (D:ubN) (v:Option L):
 2500000*(6*(a.wvx D v).uf3 339828630)<=3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.zxw D v hj
theorem jE6 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.wvx D v).wdp k=12100):
 2500000*(6*(a.wvx D v).uf3 339828630)+
  (3*(339828630+1)*0x7757a1eca2a0+2500000*12099*12100*12101)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.wvx D v).wdp j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.zxw D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 12100 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem jsl (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.wvx D v).wdp k=18000):
 2500000*(6*(a.wvx D v).uf3 339828630)+
  (3*(339828630+1)*0xad37c29ee600+2500000*17999*18000*18001)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.wvx D v).wdp j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.zxw D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18000 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem jgq (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.wvx D (some (x i))).uf3 339828630)+0xf57a346c28654a1eda0<=
  3*(339828630+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.wvx D v).wdp k) 339828630))+0xf57a346c28654a1eda0<=
      3*(339828630+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.wvx D (some (x i))).wdp [y D i]) 339828630))+_<=_
  rw[a.xjR hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-10000)=b-2000:=by change scale (a.d.wt k-10000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6100 339828630 (by decide)
   rw[show (8100:ℕ)-2000=6100 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2000=6101+q by omega]
   have h1:=xs5 (6101+q) 339828630
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.wvx D v).wdp j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.zxw D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev wlZ (v:Option L):uc7:=(b.d v).wvx D v
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
def wzk (M:Finset L):b.zkb M->Center L:=
 Sum.elim (fun z=>(b.wlZ z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10150)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem jqE (M:Finset L):
 ug2.wk0 339828630 (b.wzk f h u₀ u₁ M)=
   (∑v∈places M,(b.wlZ v).uf3 339828630)+
   Z₀.card*Fintype.card (TriangleT 10150 339828630)+
   ucL D t*Fintype.card (TriangleT 20000 339828630):=by
 rw[ug2.wk0,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.wzk f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.wlZ x.val).wdp y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.wzk f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10150:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.wzk f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.wlZ x_1.val).wdp x_2.val) 339828630))=
   ∑v∈places M,(b.wlZ v).uf3 339828630:=by
  rw[<-Finset.sum_coe_sort (places M) (fun v=>(b.wlZ v).uf3 339828630)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.wlZ i.val).wdp k) 339828630))
 rw[hL]
include w
theorem jkh (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈places M,(b.wlZ v).uf3 339828630))+
  (3*(339828630+1)*0x7757a1eca2a0+2500000*12099*12100*12101)*(regular D).card+
  (3*(339828630+1)*0xad37c29ee600+2500000*17999*18000*18001)*D.n3+
  0xf57a346c28654a1eda0*(ugf D t).card <=
  3*(339828630+1)*100050*b.funds M:=by
 let Creg:=3*(339828630+1)*0x7757a1eca2a0+2500000*12099*12100*12101
 let C3:=3*(339828630+1)*0xad37c29ee600+2500000*17999*18000*18001
 let C1:ℕ:=0xf57a346c28654a1eda0
 let R1:=(ugf D t).image (fun i=>some (x i))
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR1:R1⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=wfr (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.wlZ v).uf3 339828630))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[funds,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases live:v∈R1
 ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp live
  obtain ⟨hi1,ht⟩:=(Finset.mem_filter.mp hi).2
  have nv:some (x i)∉R:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have n3:some (x i)∉R3:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have yes:some (x i)∈R1:=Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp only[nv,n3,yes,ite_true,ite_false,Nat.add_zero]
  obtain ⟨hk,hw,_⟩:=(b.mark13 i ht).2 hi1
  exact (b.d _).jgq D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).jE6 D (some (x i)) mi mw ((b.d (some (x i))).zZv (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear*-hk3;omega))).1 hk3
   exact (b.d (some (x i))).jsl D (some (x i)) mi mw ((b.d (some (x i))).zZv (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).xab D v
theorem xZJ (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3) (zn:Z₀.card=D.n0)
 (a:wtE (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=zAU (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.wk0 B.T (b.wzk f h u₀ u₁ M)+
  Fintype.card (we8 2000 (B.W+339828630*r.natDegree+17180*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply jAK a (wvs D)
 dsimp only[zAU]
 rw[b.jqE,zn]
 have sv:=b.jkh w cl kcap
 have htn:=uk8 10150 339828630 (by decide)
 have htj:=uk8 20000 339828630 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 10150 339828630))+D.n0*((10150-1)*10150*(10150+1))=D.n0*(3*10150*(10150+1)*(339828630+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 10150 339828630))+D.n0*((10150-1)*10150*(10150+1))
      = D.n0*(6*Fintype.card (TriangleT 10150 339828630)+(10150-1)*10150*(10150+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 339828630))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(339828630+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 339828630))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 339828630)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem xZM
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.wzk f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).zZv (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[wzk,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,wlZ,mass,(m i hi).1,(m i hi).2]
 rfl
theorem jdl
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.wzk f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 18000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).zZv (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[wzk,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,wlZ,mass,(m i hi).1,(m i hi).2]
 rfl
theorem jHR
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,6100<=k/\∃j,b.wzk f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.wlZ (some (x i))).wdp [y D i],by rw[wlZ,uc7.xjR _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[wzk,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem xXH (i:I) (hi:i∈Z₀):
 ∃j,b.wzk f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 10150:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem jzX (i:I) (hi:i∈J60 D t):
 ∃j,b.wzk f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def zIC (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.wlZ v).credit i
theorem jqG (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U):
 b.reward M i <= b.zIC M i + 10000*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 10000 else 0)<=10000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward zIC
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.zBb D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.mark j inR
   have p:=bd i hi
   change (b.d (some (x j))).scored i [y D j] at sc
   rw[uc7.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:wks D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact ((b.mark13 j (a.clear j (by omega))).1 three).2.2 i hi sc
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.zBb D v k/\d.scored i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[wfr (Option.some.inj (hu.symm.trans hl))]
 have lim:10000*Uv.card<=(if v∈V then 10000 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 10000,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.scored i k then uc7.zrn d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.zrn
 by_cases sc:d.scored i k<;>by_cases goal:uc7.zBb D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split)<;>omega
def zDj (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.wlZ none).ugd i
 | some v=>(b.wlZ (some v)).ugd i+ukJ T 10150 v+ukJ (J60 D t) 20000 v
theorem jBi (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.zDj T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.wlZ (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[zDj,uc7.ugd,uc7.wmR,d,ukJ,no] at h
theorem jA2 (M:Finset L)
 (h:wtE (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.funds M:=by
  unfold funds
  rw[wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=jiB h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem jDJ (T:Finset I) (i:K):
 b.zIC M i+5*(10150*T.card+20000*ucL D t)<=
  5*(b.zDj T i none+∑v∈M,b.zDj T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.wlZ v).ws9 i)
 rw[<-Finset.mul_sum,wg4 M (fun v=>(b.wlZ v).ugd i)] at z
 change b.zIC M i<=_ at z
 simp only[zDj,Finset.sum_add_distrib,u47 _ w.grid]
 change _<=5*((b.wlZ none).ugd i+
   ((∑v∈M,(b.wlZ (some v)).ugd i)+10150*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
abbrev wov (M:Finset L):=zAU (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B-> L}
theorem xlY
 (p:b.wib f h u₀ u₁ M i z A T)
 (check:Meets (b.wzk f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.zDj T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.wlZ v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.wlZ v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[zDj,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.xbA _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.wlZ (some (x m))).ugd i=0:=by
    apply uc7.xbA
    rw[dry]
    exact uc7.blank.wl6 (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem jeO (N:Motion L (b.wov M)) (m:N.m=2000)
 (p:b.wib f h u₀ u₁ M i z A T)
 {c:Col (b.wov M)-> L}
 (check:Meets (b.wzk f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.wov M).W<b.zIC M i+5*(10150*T.card+20000*ucL D t+2000*G.natDegree)):
 wer c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.zDj T i)
  (fun x hx e=>ex x (b.jBi T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.xlY f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.xlY f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.jDJ w T i
 rw[m]
 omega
end
section
def qcY (M:Finset L):Prop:=
 wtE (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem jbU (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:wrS D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476820<=good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.qcY M/\5*(b.wov M).W<b.zIC M i+5*(10150*l+20000*ucL D t+2000*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.zcJ w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine jIJ (a:=(S i).natDegree) ps wf (wvs D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.Fbw a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[wkd,cover] at er
 unfold N47.H at er
 have sw:=b.jqG (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def qXS (q:ℕ):CapWitness:=
 ⟨true,1231,10117648144,136,106,428139,12643557046,(if q=1 then 22759108038 else 39197527137),0,0⟩
theorem xZB {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (disj:Disjoint z0 z1)
 (h:W+1950*z0.card+6000*z1.card<=12100*1476820+322168000)
 (k0:∀i∈z0,10150<=v i) (k1:∀i∈z1,6100<=v i) (k2:∀i:I,i∉z0->i∉z1->12100<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6050:ℤ)*((T.card:ℤ)-1476820)<=322168000:=by
 have lb (i:I):12100<=v i+(if i∈z0 then 1950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 1950 else 0)<=1950*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 1950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem qW9 {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K-> K[X]} {Az:K->Finset I}
 (ok:b.qcY M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=17180)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*339828630)
 (wt:ubm Q wY<=(b.wov M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10150<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6100<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->12100<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have sz:ubm Q wY<=21500000000:=wt.trans (jst ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+1950*z0.card+6000*(ugf D t).card<=12100*1476820+322168000:=by
  rw[z0c]
  change ubm Q wY<=zeX _ _ _ _ _ _ at wt
  clear*-wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 6050 17180 (q*339828630) 21500000000 322168000
   (qXS q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>xZB (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" =>Polynomial.X
section
def zeO (F n j r reg n3:ℕ):ℕ:=
 (8646313542*0xe8d4a51000+1088771*F+0xfe838936f0900*n+
  0x2856908714e880*j+2794570000000*r-
  377132240000000*reg-749001630000000*n3)/0xe8d4a51000
def zAm (F n j r reg n3:ℕ):Box:=⟨1048575,zeO F n j r reg n3,18378,364799000,by decide⟩
structure wtl (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 motion:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:zeO F n j r reg n3+816*n+6000*(n1-j)<=12950*1476820+300036000
theorem jE5 {F n j r k reg n3 n1:ℕ} (h:wtl F n j r k reg n3 n1):zeO F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem qvz (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=zeO F n j r reg n3
 0xe8d4a51000*L+377132240000000*reg+749001630000000*n3 <=
   8646313542*0xe8d4a51000+1088771*F+0xfe838936f0900*n+
   0x2856908714e880*j+2794570000000*r/\
 8646313542*0xe8d4a51000+1088771*F+0xfe838936f0900*n+
   0x2856908714e880*j+2794570000000*r <
   0xe8d4a51000*(L+1)+377132240000000*reg+749001630000000*n3:=by
 dsimp only
 set S:=8646313542*0xe8d4a51000+1088771*F+0xfe838936f0900*n+
   0x2856908714e880*j+2794570000000*r
 have hs:377132240000000*reg+749001630000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-377132240000000*reg-749001630000000*n3+377132240000000*reg+749001630000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-377132240000000*reg-749001630000000*n3) 0xe8d4a51000
 have hd2:=Nat.lt_div_mul_add (a:=S-377132240000000*reg-749001630000000*n3) (b:=0xe8d4a51000) (by decide)
 unfold zeO
 constructor<;>linarith only[eq,hd1,hd2]
theorem jgr {F n j r k reg n3 n1:ℕ} (h:wtl F n j r k reg n3 n1):
 F<=0x31bced02db0000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(qvz F n j r reg n3 many).2
 omega
theorem jmX {F n j r k reg n3 n1 A:ℕ} (h:wtl F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    0xa0ae6e05a5040ee2de0*(n1-j)+
    (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)*reg+
    (3*(364799000+1)*0x65ff2bbef240+2500000*18849*18850*18851)*n3 <=
    3*(364799000+1)*100050*F+
    2500000*((3*(364799000+1)*12134*12135-12133*12134*12135)*n+
             (3*(364799000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (we8 320 (zeO F n j r reg n3+364799000*r+18378*k) 1048575)<
 Fintype.card (Col (zAm F n j r reg n3)):=by
 have c:=columns (zAm F n j r reg n3)
 simp only[zAm] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=qvz F n j r reg n3 h56
 have hcap:1048575*320<=zeO F n j r reg n3+364799000*r+18378*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 320 (zeO F n j r reg n3+364799000*r+18378*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable {i:ℕ}
section
open ug2
section
theorem joP {w n m v db dt du ix back j l g reg a h q F E boost:ℕ}
 (ps:qrZ ((w:ℤ)-5242874) n m v db dt du ix back j l g boost)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:50*q+boost<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+34750*1476820+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+34750*(l+j)) (degree:db<=g+a):
 wtl F n j db (db+dt+ix) reg v m/\
 5*zeO F n j db reg v<E+5*(12134*l+20000*j+320*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain ⟨hlo,_⟩:=qvz F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(0xe8d4a51000:ℤ)*(zeO F n j db reg v:ℤ)+377132240000000*reg+749001630000000*v <=
   8646313542*0xe8d4a51000+1088771*F+0xfe838936f0900*n+
   0x2856908714e880*j+2794570000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(zeO F n j db reg v:ℤ)+816*n+6000*((m-j:ℕ):ℤ)<=12950*1476820+300036000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+34750*1476820+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+34750*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+boost<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(zeO F n j db reg v:ℤ)<E+5*(12134*l+20000*j+320*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg boost]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def zAu (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def zrG (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if zAu D v k/\15750<=a.d.wt k then a.d.wt k-5750 else a.d.wt k
def wuP (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,zrG a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold zrG
    split<;>omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem xnN (D:ubN) (v:Option L) (k:List L):
 (a.wuP D v).d.wt k <= a.d.wt k:=by
 change zrG a D v k<=a.d.wt k
 unfold zrG
 split<;>omega
theorem jbC (D:ubN) (v:Option L) (k:List L):
 (a.wuP D v).wdp k <= a.wdp k:=by
 have h:=a.xnN D v k
 unfold wdp scale
 omega
theorem xg0 (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.wuP D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.wmR i) fun k _=>a.jbC D v k
theorem zYQ {i:I} (hi:D.k i=2\/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:15750<=t):
 (a.wuP D (some (x i))).wdp [y D i]=scale (t-5750):=by
 have h:zAu D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (zrG a D (some (x i)) [y D i])=_
 rw[zrG,hw,ite_eq_left ⟨h,ht⟩]
theorem xl7 {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.wuP D (some (x i))).wdp [y D i]=scale (a.d.wt [y D i]-5750):=by
 have h:zAu D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (zrG a D (some (x i)) [y D i])=_
 rw[zrG,ite_eq_left ⟨h,by omega⟩]
theorem zyI (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT ((a.wuP D v).wdp k) 364799000))<=3*(364799000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.wuP D v).wmp 364799000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.xnN D v k) _))
theorem xlB (D:ubN) (v:Option L):
 2500000*(6*(a.wuP D v).uf3 364799000)<=3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.zyI D v hj
theorem jpm (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.wuP D v).wdp k=12950):
 2500000*(6*(a.wuP D v).uf3 364799000)+
  (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.wuP D v).wdp j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.zyI D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 12950 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem jvO (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.wuP D v).wdp k=18850):
 2500000*(6*(a.wuP D v).uf3 364799000)+
  (3*(364799000+1)*0x65ff2bbef240+2500000*18849*18850*18851)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.wuP D v).wdp j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.zyI D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18850 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem jk5 (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.wuP D (some (x i))).uf3 364799000)+0xa0ae6e05a5040ee2de0<=
  3*(364799000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.wuP D v).wdp k) 364799000))+0xa0ae6e05a5040ee2de0<=
      3*(364799000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.wuP D (some (x i))).wdp [y D i]) 364799000))+_<=_
  rw[a.xl7 hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-5750)=b-1150:=by change scale (a.d.wt k-5750)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6950 364799000 (by decide)
   rw[show (8100:ℕ)-1150=6950 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-1150=6951+q by omega]
   have h1:=xs5 (6951+q) 364799000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.wuP D v).wdp j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.zyI D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev wlK (v:Option L):uc7:=(b.d v).wuP D v
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
def wzz (M:Finset L):b.zkb M->Center L:=
 Sum.elim (fun z=>(b.wlK z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 12134)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem jum (M:Finset L):
 ug2.wk0 364799000 (b.wzz f h u₀ u₁ M)=
   (∑v∈places M,(b.wlK v).uf3 364799000)+
   Z₀.card*Fintype.card (TriangleT 12134 364799000)+
   ucL D t*Fintype.card (TriangleT 20000 364799000):=by
 rw[ug2.wk0,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.wzz f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.wlK x.val).wdp y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.wzz f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=12134:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.wzz f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.wlK x_1.val).wdp x_2.val) 364799000))=
   ∑v∈places M,(b.wlK v).uf3 364799000:=by
  rw[<-Finset.sum_coe_sort (places M) (fun v=>(b.wlK v).uf3 364799000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.wlK i.val).wdp k) 364799000))
 rw[hL]
include w
theorem jxh (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈places M,(b.wlK v).uf3 364799000))+
  (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)*(regular D).card+
  (3*(364799000+1)*0x65ff2bbef240+2500000*18849*18850*18851)*D.n3+
  0xa0ae6e05a5040ee2de0*(ugf D t).card <=
  3*(364799000+1)*100050*b.funds M:=by
 let Creg:=3*(364799000+1)*77984887500000+2500000*12949*12950*12951
 let C3:=3*(364799000+1)*0x65ff2bbef240+2500000*18849*18850*18851
 let C1:ℕ:=0xa0ae6e05a5040ee2de0
 let R1:=(ugf D t).image (fun i=>some (x i))
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR1:R1⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=wfr (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.wlK v).uf3 364799000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[funds,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases live:v∈R1
 ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp live
  obtain ⟨hi1,ht⟩:=(Finset.mem_filter.mp hi).2
  have nv:some (x i)∉R:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have n3:some (x i)∉R3:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have yes:some (x i)∈R1:=Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp only[nv,n3,yes,ite_true,ite_false,Nat.add_zero]
  obtain ⟨hk,hw,_⟩:=(b.mark13 i ht).2 hi1
  exact (b.d _).jk5 D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).jpm D (some (x i)) mi mw ((b.d (some (x i))).zYQ (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear*-hk3;omega))).1 hk3
   exact (b.d (some (x i))).jvO D (some (x i)) mi mw ((b.d (some (x i))).zYQ (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).xlB D v
theorem xZ7 (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3) (zn:Z₀.card=D.n0)
 (a:wtl (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=zAm (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.wk0 B.T (b.wzz f h u₀ u₁ M)+
  Fintype.card (we8 320 (B.W+364799000*r.natDegree+18378*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply jmX a (wvs D)
 dsimp only[zAm]
 rw[b.jum,zn]
 have sv:=b.jxh w cl kcap
 have htn:=uk8 12134 364799000 (by decide)
 have htj:=uk8 20000 364799000 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 12134 364799000))+D.n0*((12134-1)*12134*(12134+1))=D.n0*(3*12134*(12134+1)*(364799000+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 12134 364799000))+D.n0*((12134-1)*12134*(12134+1))
      = D.n0*(6*Fintype.card (TriangleT 12134 364799000)+(12134-1)*12134*(12134+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 364799000))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(364799000+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 364799000))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 364799000)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem jnJ
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.wzz f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12950:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).zYQ (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[wzz,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,wlK,mass,(m i hi).1,(m i hi).2]
 rfl
theorem xYm
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.wzz f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 18850:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).zYQ (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[wzz,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,wlK,mass,(m i hi).1,(m i hi).2]
 rfl
theorem jDy
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,6950<=k/\∃j,b.wzz f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.wlK (some (x i))).wdp [y D i],by rw[wlK,uc7.xl7 _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[wzz,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem jqq (i:I) (hi:i∈Z₀):
 ∃j,b.wzz f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12134:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem jsd (i:I) (hi:i∈J60 D t):
 ∃j,b.wzz f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def zK2 (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.wlK v).credit i
theorem jhM (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U):
 b.reward M i <= b.zK2 M i + 5750*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 5750 else 0)<=5750*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward zK2
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.zAu D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.mark j inR
   have p:=bd i hi
   change (b.d (some (x j))).scored i [y D j] at sc
   rw[uc7.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:wks D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact ((b.mark13 j (a.clear j (by omega))).1 three).2.2 i hi sc
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.zAu D v k/\d.scored i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[wfr (Option.some.inj (hu.symm.trans hl))]
 have lim:5750*Uv.card<=(if v∈V then 5750 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 5750,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.scored i k then uc7.zrG d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.zrG
 by_cases sc:d.scored i k<;>by_cases goal:uc7.zAu D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split)<;>omega
def zDt (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.wlK none).ugd i
 | some v=>(b.wlK (some v)).ugd i+ukJ T 12134 v+ukJ (J60 D t) 20000 v
theorem jzb (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.zDt T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.wlK (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[zDt,uc7.ugd,uc7.wmR,d,ukJ,no] at h
theorem joJ (M:Finset L)
 (h:wtl (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.funds M:=by
  unfold funds
  rw[wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=jgr h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem jqh (T:Finset I) (i:K):
 b.zK2 M i+5*(12134*T.card+20000*ucL D t)<=
  5*(b.zDt T i none+∑v∈M,b.zDt T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.wlK v).ws9 i)
 rw[<-Finset.mul_sum,wg4 M (fun v=>(b.wlK v).ugd i)] at z
 change b.zK2 M i<=_ at z
 simp only[zDt,Finset.sum_add_distrib,u47 _ w.grid]
 change _<=5*((b.wlK none).ugd i+
   ((∑v∈M,(b.wlK (some v)).ugd i)+12134*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
abbrev wop (M:Finset L):=zAm (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B-> L}
theorem qZk
 (p:b.wib f h u₀ u₁ M i z A T)
 (check:Meets (b.wzz f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.zDt T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.wlK v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.wlK v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[zDt,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.xg0 _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.wlK (some (x m))).ugd i=0:=by
    apply uc7.xg0
    rw[dry]
    exact uc7.blank.wl6 (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem jqS (N:Motion L (b.wop M)) (m:N.m=320)
 (p:b.wib f h u₀ u₁ M i z A T)
 {c:Col (b.wop M)-> L}
 (check:Meets (b.wzz f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.wop M).W<b.zK2 M i+5*(12134*T.card+20000*ucL D t+320*G.natDegree)):
 wer c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.zDt T i)
  (fun x hx e=>ex x (b.jzb T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.qZk f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.qZk f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.jqh w T i
 rw[m]
 omega
end
section
def qbQ (M:Finset L):Prop:=
 wtl (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem xYV (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:wrW D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476820<=good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.qbQ M/\5*(b.wop M).W<b.zK2 M i+5*(12134*l+20000*ucL D t+320*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.zcJ w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine joP (a:=(S i).natDegree) ps wf (wvs D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.Fbw a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[wkd,cover] at er
 unfold N47.H at er
 have sw:=b.jhM (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def xmq (q:ℕ):CapWitness:=
 ⟨true,1147,9828572482,140,113,428132,11776476672,(if q=1 then 21602952002 else 37318755251),0,0⟩
theorem jjb {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (disj:Disjoint z0 z1)
 (h:W+816*z0.card+6000*z1.card<=12950*1476820+300036000)
 (k0:∀i∈z0,12134<=v i) (k1:∀i∈z1,6950<=v i) (k2:∀i:I,i∉z0->i∉z1->12950<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6475:ℤ)*((T.card:ℤ)-1476820)<=300036000:=by
 have lb (i:I):12950<=v i+(if i∈z0 then 816 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 816 else 0)<=816*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 816 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem qXK {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K-> K[X]} {Az:K->Finset I}
 (ok:b.qbQ M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=18378)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*364799000)
 (wt:ubm Q wY<=(b.wop M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,12134<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6950<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->12950<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have sz:ubm Q wY<=21500000000:=wt.trans (jE5 ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+816*z0.card+6000*(ugf D t).card<=12950*1476820+300036000:=by
  rw[z0c]
  change ubm Q wY<=zeO _ _ _ _ _ _ at wt
  clear*-wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 6475 18378 (q*364799000) 21500000000 300036000
   (xmq q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>jjb (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" =>Polynomial.X
section
def zeP (F n j r reg n3:ℕ):ℕ:=
 (7272211755*0xe8d4a51000+1164689*F+4568740160000000*n+
  0x2c4c3a73ce8f80*j+1683300000000*r-
  700271320000000*reg-0x4f02a9a02a580*n3)/0xe8d4a51000
def zAV (F n j r reg n3:ℕ):Box:=⟨1048575,zeP F n j r reg n3,17180,339828630,by decide⟩
structure wto (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 motion:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:zeP F n j r reg n3+762*n+6000*(n1-j)<=12100*1476820+322168000
theorem jIO {F n j r k reg n3 n1:ℕ} (h:wto F n j r k reg n3 n1):zeP F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem qvg (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=zeP F n j r reg n3
 0xe8d4a51000*L+700271320000000*reg+0x4f02a9a02a580*n3 <=
   7272211755*0xe8d4a51000+1164689*F+4568740160000000*n+
   0x2c4c3a73ce8f80*j+1683300000000*r/\
 7272211755*0xe8d4a51000+1164689*F+4568740160000000*n+
   0x2c4c3a73ce8f80*j+1683300000000*r <
   0xe8d4a51000*(L+1)+700271320000000*reg+0x4f02a9a02a580*n3:=by
 dsimp only
 set S:=7272211755*0xe8d4a51000+1164689*F+4568740160000000*n+
   0x2c4c3a73ce8f80*j+1683300000000*r
 have hs:700271320000000*reg+0x4f02a9a02a580*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-700271320000000*reg-0x4f02a9a02a580*n3+700271320000000*reg+0x4f02a9a02a580*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-700271320000000*reg-0x4f02a9a02a580*n3) 0xe8d4a51000
 have hd2:=Nat.lt_div_mul_add (a:=S-700271320000000*reg-0x4f02a9a02a580*n3) (b:=0xe8d4a51000) (by decide)
 unfold zeP
 constructor<;>linarith only[eq,hd1,hd2]
theorem jy4 {F n j r k reg n3 n1:ℕ} (h:wto F n j r k reg n3 n1):
 F<=0x31bced02db0000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(qvg F n j r reg n3 many).2
 omega
theorem jAZ {F n j r k reg n3 n1 A:ℕ} (h:wto F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    0xf57a346c28654a1eda0*(n1-j)+
    (3*(339828630+1)*0x7757a1eca2a0+2500000*12099*12100*12101)*reg+
    (3*(339828630+1)*0xad37c29ee600+2500000*17999*18000*18001)*n3 <=
    3*(339828630+1)*100050*F+
    2500000*((3*(339828630+1)*11338*11339-11337*11338*11339)*n+
             (3*(339828630+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (we8 240 (zeP F n j r reg n3+339828630*r+17180*k) 1048575)<
 Fintype.card (Col (zAV F n j r reg n3)):=by
 have c:=columns (zAV F n j r reg n3)
 simp only[zAV] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=qvg F n j r reg n3 h56
 have hcap:1048575*240<=zeP F n j r reg n3+339828630*r+17180*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 240 (zeP F n j r reg n3+339828630*r+17180*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable {i:ℕ}
section
open ug2
section
theorem jmL {w n m v db dt du ix back j l g reg a h q F E boost:ℕ}
 (ps:qrs ((w:ℤ)-5242874) n m v db dt du ix back j l g boost)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:50*q+boost<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+30500*1476820+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+30500*(l+j)) (degree:db<=g+a):
 wto F n j db (db+dt+ix) reg v m/\
 5*zeP F n j db reg v<E+5*(11338*l+20000*j+240*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain ⟨hlo,_⟩:=qvg F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(0xe8d4a51000:ℤ)*(zeP F n j db reg v:ℤ)+700271320000000*reg+0x4f02a9a02a580*v <=
   7272211755*0xe8d4a51000+1164689*F+4568740160000000*n+
   0x2c4c3a73ce8f80*j+1683300000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(zeP F n j db reg v:ℤ)+762*n+6000*((m-j:ℕ):ℤ)<=12100*1476820+322168000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+30500*1476820+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+30500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+boost<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(zeP F n j db reg v:ℤ)<E+5*(11338*l+20000*j+240*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg boost]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def zBL (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def zrV (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if zBL D v k/\20000<=a.d.wt k then a.d.wt k-10000 else a.d.wt k
def wuC (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,zrV a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold zrV
    split<;>omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem qXD (D:ubN) (v:Option L) (k:List L):
 (a.wuC D v).d.wt k <= a.d.wt k:=by
 change zrV a D v k<=a.d.wt k
 unfold zrV
 split<;>omega
theorem xZb (D:ubN) (v:Option L) (k:List L):
 (a.wuC D v).wdp k <= a.wdp k:=by
 have h:=a.qXD D v k
 unfold wdp scale
 omega
theorem xgf (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.wuC D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.wmR i) fun k _=>a.xZb D v k
theorem zZC {i:I} (hi:D.k i=2\/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:20000<=t):
 (a.wuC D (some (x i))).wdp [y D i]=scale (t-10000):=by
 have h:zBL D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (zrV a D (some (x i)) [y D i])=_
 rw[zrV,hw,ite_eq_left ⟨h,ht⟩]
theorem xc1 {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.wuC D (some (x i))).wdp [y D i]=scale (a.d.wt [y D i]-10000):=by
 have h:zBL D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (zrV a D (some (x i)) [y D i])=_
 rw[zrV,ite_eq_left ⟨h,by omega⟩]
theorem zyu (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT ((a.wuC D v).wdp k) 339828630))<=3*(339828630+1)*100050*(a.d.wt k)^2:=by
 exact ((a.wuC D v).wmp 339828630 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.qXD D v k) _))
theorem xad (D:ubN) (v:Option L):
 2500000*(6*(a.wuC D v).uf3 339828630)<=3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.zyu D v hj
theorem jsO (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.wuC D v).wdp k=12100):
 2500000*(6*(a.wuC D v).uf3 339828630)+
  (3*(339828630+1)*0x7757a1eca2a0+2500000*12099*12100*12101)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.wuC D v).wdp j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.zyu D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 12100 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem jIV (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.wuC D v).wdp k=18000):
 2500000*(6*(a.wuC D v).uf3 339828630)+
  (3*(339828630+1)*0xad37c29ee600+2500000*17999*18000*18001)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.wuC D v).wdp j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.zyu D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18000 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem jiI (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.wuC D (some (x i))).uf3 339828630)+0xf57a346c28654a1eda0<=
  3*(339828630+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.wuC D v).wdp k) 339828630))+0xf57a346c28654a1eda0<=
      3*(339828630+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.wuC D (some (x i))).wdp [y D i]) 339828630))+_<=_
  rw[a.xc1 hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-10000)=b-2000:=by change scale (a.d.wt k-10000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6100 339828630 (by decide)
   rw[show (8100:ℕ)-2000=6100 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2000=6101+q by omega]
   have h1:=xs5 (6101+q) 339828630
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.wuC D v).wdp j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.zyu D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev wlP (v:Option L):uc7:=(b.d v).wuC D v
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
def wzy (M:Finset L):b.zkb M->Center L:=
 Sum.elim (fun z=>(b.wlP z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 11338)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem jr7 (M:Finset L):
 ug2.wk0 339828630 (b.wzy f h u₀ u₁ M)=
   (∑v∈places M,(b.wlP v).uf3 339828630)+
   Z₀.card*Fintype.card (TriangleT 11338 339828630)+
   ucL D t*Fintype.card (TriangleT 20000 339828630):=by
 rw[ug2.wk0,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.wzy f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.wlP x.val).wdp y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.wzy f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=11338:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.wzy f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.wlP x_1.val).wdp x_2.val) 339828630))=
   ∑v∈places M,(b.wlP v).uf3 339828630:=by
  rw[<-Finset.sum_coe_sort (places M) (fun v=>(b.wlP v).uf3 339828630)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.wlP i.val).wdp k) 339828630))
 rw[hL]
include w
theorem jkq (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈places M,(b.wlP v).uf3 339828630))+
  (3*(339828630+1)*0x7757a1eca2a0+2500000*12099*12100*12101)*(regular D).card+
  (3*(339828630+1)*0xad37c29ee600+2500000*17999*18000*18001)*D.n3+
  0xf57a346c28654a1eda0*(ugf D t).card <=
  3*(339828630+1)*100050*b.funds M:=by
 let Creg:=3*(339828630+1)*0x7757a1eca2a0+2500000*12099*12100*12101
 let C3:=3*(339828630+1)*0xad37c29ee600+2500000*17999*18000*18001
 let C1:ℕ:=0xf57a346c28654a1eda0
 let R1:=(ugf D t).image (fun i=>some (x i))
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR1:R1⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=wfr (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.wlP v).uf3 339828630))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[funds,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases live:v∈R1
 ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp live
  obtain ⟨hi1,ht⟩:=(Finset.mem_filter.mp hi).2
  have nv:some (x i)∉R:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have n3:some (x i)∉R3:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have yes:some (x i)∈R1:=Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp only[nv,n3,yes,ite_true,ite_false,Nat.add_zero]
  obtain ⟨hk,hw,_⟩:=(b.mark13 i ht).2 hi1
  exact (b.d _).jiI D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).jsO D (some (x i)) mi mw ((b.d (some (x i))).zZC (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear*-hk3;omega))).1 hk3
   exact (b.d (some (x i))).jIV D (some (x i)) mi mw ((b.d (some (x i))).zZC (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).xad D v
theorem jy7 (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3) (zn:Z₀.card=D.n0)
 (a:wto (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=zAV (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.wk0 B.T (b.wzy f h u₀ u₁ M)+
  Fintype.card (we8 240 (B.W+339828630*r.natDegree+17180*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply jAZ a (wvs D)
 dsimp only[zAV]
 rw[b.jr7,zn]
 have sv:=b.jkq w cl kcap
 have htn:=uk8 11338 339828630 (by decide)
 have htj:=uk8 20000 339828630 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 11338 339828630))+D.n0*((11338-1)*11338*(11338+1))=D.n0*(3*11338*(11338+1)*(339828630+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 11338 339828630))+D.n0*((11338-1)*11338*(11338+1))
      = D.n0*(6*Fintype.card (TriangleT 11338 339828630)+(11338-1)*11338*(11338+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 339828630))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(339828630+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 339828630))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 339828630)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem jcd
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.wzy f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).zZC (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[wzy,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,wlP,mass,(m i hi).1,(m i hi).2]
 rfl
theorem jzE
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.wzy f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 18000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).zZC (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[wzy,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,wlP,mass,(m i hi).1,(m i hi).2]
 rfl
theorem joO
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,6100<=k/\∃j,b.wzy f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.wlP (some (x i))).wdp [y D i],by rw[wlP,uc7.xc1 _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[wzy,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem jxp (i:I) (hi:i∈Z₀):
 ∃j,b.wzy f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 11338:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem jbr (i:I) (hi:i∈J60 D t):
 ∃j,b.wzy f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def zJ2 (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.wlP v).credit i
theorem jdI (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U):
 b.reward M i <= b.zJ2 M i + 10000*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 10000 else 0)<=10000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward zJ2
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.zBL D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.mark j inR
   have p:=bd i hi
   change (b.d (some (x j))).scored i [y D j] at sc
   rw[uc7.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:wks D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact ((b.mark13 j (a.clear j (by omega))).1 three).2.2 i hi sc
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.zBL D v k/\d.scored i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[wfr (Option.some.inj (hu.symm.trans hl))]
 have lim:10000*Uv.card<=(if v∈V then 10000 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 10000,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.scored i k then uc7.zrV d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.zrV
 by_cases sc:d.scored i k<;>by_cases goal:uc7.zBL D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split)<;>omega
def zCL (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.wlP none).ugd i
 | some v=>(b.wlP (some v)).ugd i+ukJ T 11338 v+ukJ (J60 D t) 20000 v
theorem jHp (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.zCL T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.wlP (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[zCL,uc7.ugd,uc7.wmR,d,ukJ,no] at h
theorem jbJ (M:Finset L)
 (h:wto (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.funds M:=by
  unfold funds
  rw[wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=jy4 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem jyD (T:Finset I) (i:K):
 b.zJ2 M i+5*(11338*T.card+20000*ucL D t)<=
  5*(b.zCL T i none+∑v∈M,b.zCL T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.wlP v).ws9 i)
 rw[<-Finset.mul_sum,wg4 M (fun v=>(b.wlP v).ugd i)] at z
 change b.zJ2 M i<=_ at z
 simp only[zCL,Finset.sum_add_distrib,u47 _ w.grid]
 change _<=5*((b.wlP none).ugd i+
   ((∑v∈M,(b.wlP (some v)).ugd i)+11338*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
abbrev wow (M:Finset L):=zAV (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B-> L}
theorem qZQ
 (p:b.wib f h u₀ u₁ M i z A T)
 (check:Meets (b.wzy f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.zCL T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.wlP v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.wlP v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[zCL,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.xgf _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.wlP (some (x m))).ugd i=0:=by
    apply uc7.xgf
    rw[dry]
    exact uc7.blank.wl6 (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem jch (N:Motion L (b.wow M)) (m:N.m=240)
 (p:b.wib f h u₀ u₁ M i z A T)
 {c:Col (b.wow M)-> L}
 (check:Meets (b.wzy f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.wow M).W<b.zJ2 M i+5*(11338*T.card+20000*ucL D t+240*G.natDegree)):
 wer c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.zCL T i)
  (fun x hx e=>ex x (b.jHp T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.qZQ f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.qZQ f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.jyD w T i
 rw[m]
 omega
end
section
def zWb (M:Finset L):Prop:=
 wto (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem jAi (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:wrK D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476820<=good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.zWb M/\5*(b.wow M).W<b.zJ2 M i+5*(11338*l+20000*ucL D t+240*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.zcJ w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine jmL (a:=(S i).natDegree) ps wf (wvs D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.Fbw a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[wkd,cover] at er
 unfold N47.H at er
 have sw:=b.jdI (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def qZT (q:ℕ):CapWitness:=
 ⟨true,1231,10117648144,136,106,428139,12643557046,(if q=1 then 22759108038 else 39197527137),0,0⟩
theorem jH7 {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (disj:Disjoint z0 z1)
 (h:W+762*z0.card+6000*z1.card<=12100*1476820+322168000)
 (k0:∀i∈z0,11338<=v i) (k1:∀i∈z1,6100<=v i) (k2:∀i:I,i∉z0->i∉z1->12100<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6050:ℤ)*((T.card:ℤ)-1476820)<=322168000:=by
 have lb (i:I):12100<=v i+(if i∈z0 then 762 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 762 else 0)<=762*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 762 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem xoR {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K-> K[X]} {Az:K->Finset I}
 (ok:b.zWb M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=17180)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*339828630)
 (wt:ubm Q wY<=(b.wow M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,11338<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6100<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->12100<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have sz:ubm Q wY<=21500000000:=wt.trans (jIO ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+762*z0.card+6000*(ugf D t).card<=12100*1476820+322168000:=by
  rw[z0c]
  change ubm Q wY<=zeP _ _ _ _ _ _ at wt
  clear*-wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 6050 17180 (q*339828630) 21500000000 322168000
   (qZT q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>jH7 (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" =>Polynomial.X
section
def zei (F n j r reg n3:ℕ):ℕ:=
 (7827612244*0xe8d4a51000+1133482*F+0xd83562f3a1400*n+
  0x2aab3d75d38a00*j+0x6716ef326a00*r-
  562552530000000*reg-0x3f7b733c8b780*n3)/0xe8d4a51000
def zz8 (F n j r reg n3:ℕ):Box:=⟨1048575,zei F n j r reg n3,17653,364799000,by decide⟩
structure wtF (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 motion:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:zei F n j r reg n3+1950*n+6000*(n1-j)<=12450*1476820+300036000
theorem jhH {F n j r k reg n3 n1:ℕ} (h:wtF F n j r k reg n3 n1):zei F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem qtv (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=zei F n j r reg n3
 0xe8d4a51000*L+562552530000000*reg+0x3f7b733c8b780*n3 <=
   7827612244*0xe8d4a51000+1133482*F+0xd83562f3a1400*n+
   0x2aab3d75d38a00*j+0x6716ef326a00*r/\
 7827612244*0xe8d4a51000+1133482*F+0xd83562f3a1400*n+
   0x2aab3d75d38a00*j+0x6716ef326a00*r <
   0xe8d4a51000*(L+1)+562552530000000*reg+0x3f7b733c8b780*n3:=by
 dsimp only
 set S:=7827612244*0xe8d4a51000+1133482*F+0xd83562f3a1400*n+
   0x2aab3d75d38a00*j+0x6716ef326a00*r
 have hs:562552530000000*reg+0x3f7b733c8b780*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-562552530000000*reg-0x3f7b733c8b780*n3+562552530000000*reg+0x3f7b733c8b780*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-562552530000000*reg-0x3f7b733c8b780*n3) 0xe8d4a51000
 have hd2:=Nat.lt_div_mul_add (a:=S-562552530000000*reg-0x3f7b733c8b780*n3) (b:=0xe8d4a51000) (by decide)
 unfold zei
 constructor<;>linarith only[eq,hd1,hd2]
theorem jxq {F n j r k reg n3 n1:ℕ} (h:wtF F n j r k reg n3 n1):
 F<=0x31bced02db0000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(qtv F n j r reg n3 many).2
 omega
theorem jwI {F n j r k reg n3 n1 A:ℕ} (h:wtF F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    0xdecb354c3462994cde0*(n1-j)+
    (3*(364799000+1)*0x63cdef7ea560+2500000*12449*12450*12451)*reg+
    (3*(364799000+1)*0x904a163bd6c0+2500000*18349*18350*18351)*n3 <=
    3*(364799000+1)*100050*F+
    2500000*((3*(364799000+1)*10500*10501-10499*10500*10501)*n+
             (3*(364799000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (we8 2000 (zei F n j r reg n3+364799000*r+17653*k) 1048575)<
 Fintype.card (Col (zz8 F n j r reg n3)):=by
 have c:=columns (zz8 F n j r reg n3)
 simp only[zz8] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=qtv F n j r reg n3 h56
 have hcap:1048575*2000<=zei F n j r reg n3+364799000*r+17653*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2000 (zei F n j r reg n3+364799000*r+17653*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable {i:ℕ}
section
open ug2
section
theorem jgO {w n m v db dt du ix back j l g reg a h q F E boost:ℕ}
 (ps:qth ((w:ℤ)-5242874) n m v db dt du ix back j l g boost)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:50*q+boost<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+32250*1476820+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+32250*(l+j)) (degree:db<=g+a):
 wtF F n j db (db+dt+ix) reg v m/\
 5*zei F n j db reg v<E+5*(10500*l+20000*j+2000*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain ⟨hlo,_⟩:=qtv F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(0xe8d4a51000:ℤ)*(zei F n j db reg v:ℤ)+562552530000000*reg+0x3f7b733c8b780*v <=
   7827612244*0xe8d4a51000+1133482*F+0xd83562f3a1400*n+
   0x2aab3d75d38a00*j+0x6716ef326a00*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(zei F n j db reg v:ℤ)+1950*n+6000*((m-j:ℕ):ℤ)<=12450*1476820+300036000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+32250*1476820+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+32250*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+boost<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(zei F n j db reg v:ℤ)<E+5*(10500*l+20000*j+2000*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg boost]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def zCb (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def zrM (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if zCb D v k/\18250<=a.d.wt k then a.d.wt k-8250 else a.d.wt k
def wu7 (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,zrM a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold zrM
    split<;>omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem xiB (D:ubN) (v:Option L) (k:List L):
 (a.wu7 D v).d.wt k <= a.d.wt k:=by
 change zrM a D v k<=a.d.wt k
 unfold zrM
 split<;>omega
theorem jbT (D:ubN) (v:Option L) (k:List L):
 (a.wu7 D v).wdp k <= a.wdp k:=by
 have h:=a.xiB D v k
 unfold wdp scale
 omega
theorem xmc (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.wu7 D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.wmR i) fun k _=>a.jbT D v k
theorem zZ2 {i:I} (hi:D.k i=2\/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:18250<=t):
 (a.wu7 D (some (x i))).wdp [y D i]=scale (t-8250):=by
 have h:zCb D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (zrM a D (some (x i)) [y D i])=_
 rw[zrM,hw,ite_eq_left ⟨h,ht⟩]
theorem qYp {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.wu7 D (some (x i))).wdp [y D i]=scale (a.d.wt [y D i]-8250):=by
 have h:zCb D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (zrM a D (some (x i)) [y D i])=_
 rw[zrM,ite_eq_left ⟨h,by omega⟩]
theorem zxC (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT ((a.wu7 D v).wdp k) 364799000))<=3*(364799000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.wu7 D v).wmp 364799000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.xiB D v k) _))
theorem xlc (D:ubN) (v:Option L):
 2500000*(6*(a.wu7 D v).uf3 364799000)<=3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.zxC D v hj
theorem jJa (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.wu7 D v).wdp k=12450):
 2500000*(6*(a.wu7 D v).uf3 364799000)+
  (3*(364799000+1)*0x63cdef7ea560+2500000*12449*12450*12451)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.wu7 D v).wdp j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.zxC D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 12450 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem jIr (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.wu7 D v).wdp k=18350):
 2500000*(6*(a.wu7 D v).uf3 364799000)+
  (3*(364799000+1)*0x904a163bd6c0+2500000*18349*18350*18351)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.wu7 D v).wdp j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.zxC D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18350 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem jtq (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.wu7 D (some (x i))).uf3 364799000)+0xdecb354c3462994cde0<=
  3*(364799000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.wu7 D v).wdp k) 364799000))+0xdecb354c3462994cde0<=
      3*(364799000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.wu7 D (some (x i))).wdp [y D i]) 364799000))+_<=_
  rw[a.qYp hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-8250)=b-1650:=by change scale (a.d.wt k-8250)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6450 364799000 (by decide)
   rw[show (8100:ℕ)-1650=6450 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-1650=6451+q by omega]
   have h1:=xs5 (6451+q) 364799000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.wu7 D v).wdp j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.zxC D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev wlO (v:Option L):uc7:=(b.d v).wu7 D v
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
def wzP (M:Finset L):b.zkb M->Center L:=
 Sum.elim (fun z=>(b.wlO z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10500)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem xYn (M:Finset L):
 ug2.wk0 364799000 (b.wzP f h u₀ u₁ M)=
   (∑v∈places M,(b.wlO v).uf3 364799000)+
   Z₀.card*Fintype.card (TriangleT 10500 364799000)+
   ucL D t*Fintype.card (TriangleT 20000 364799000):=by
 rw[ug2.wk0,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.wzP f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.wlO x.val).wdp y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.wzP f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10500:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.wzP f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.wlO x_1.val).wdp x_2.val) 364799000))=
   ∑v∈places M,(b.wlO v).uf3 364799000:=by
  rw[<-Finset.sum_coe_sort (places M) (fun v=>(b.wlO v).uf3 364799000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.wlO i.val).wdp k) 364799000))
 rw[hL]
include w
theorem jkK (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈places M,(b.wlO v).uf3 364799000))+
  (3*(364799000+1)*0x63cdef7ea560+2500000*12449*12450*12451)*(regular D).card+
  (3*(364799000+1)*0x904a163bd6c0+2500000*18349*18350*18351)*D.n3+
  0xdecb354c3462994cde0*(ugf D t).card <=
  3*(364799000+1)*100050*b.funds M:=by
 let Creg:=3*(364799000+1)*0x63cdef7ea560+2500000*12449*12450*12451
 let C3:=3*(364799000+1)*0x904a163bd6c0+2500000*18349*18350*18351
 let C1:ℕ:=0xdecb354c3462994cde0
 let R1:=(ugf D t).image (fun i=>some (x i))
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR1:R1⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=wfr (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.wlO v).uf3 364799000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[funds,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases live:v∈R1
 ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp live
  obtain ⟨hi1,ht⟩:=(Finset.mem_filter.mp hi).2
  have nv:some (x i)∉R:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have n3:some (x i)∉R3:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have yes:some (x i)∈R1:=Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp only[nv,n3,yes,ite_true,ite_false,Nat.add_zero]
  obtain ⟨hk,hw,_⟩:=(b.mark13 i ht).2 hi1
  exact (b.d _).jtq D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).jJa D (some (x i)) mi mw ((b.d (some (x i))).zZ2 (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear*-hk3;omega))).1 hk3
   exact (b.d (some (x i))).jIr D (some (x i)) mi mw ((b.d (some (x i))).zZ2 (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).xlc D v
theorem jiV (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3) (zn:Z₀.card=D.n0)
 (a:wtF (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=zz8 (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.wk0 B.T (b.wzP f h u₀ u₁ M)+
  Fintype.card (we8 2000 (B.W+364799000*r.natDegree+17653*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply jwI a (wvs D)
 dsimp only[zz8]
 rw[b.xYn,zn]
 have sv:=b.jkK w cl kcap
 have htn:=uk8 10500 364799000 (by decide)
 have htj:=uk8 20000 364799000 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 10500 364799000))+D.n0*((10500-1)*10500*(10500+1))=D.n0*(3*10500*(10500+1)*(364799000+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 10500 364799000))+D.n0*((10500-1)*10500*(10500+1))
      = D.n0*(6*Fintype.card (TriangleT 10500 364799000)+(10500-1)*10500*(10500+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 364799000))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(364799000+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 364799000))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 364799000)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem xZ2
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.wzP f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12450:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).zZ2 (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[wzP,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,wlO,mass,(m i hi).1,(m i hi).2]
 rfl
theorem xXe
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.wzP f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 18350:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).zZ2 (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[wzP,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,wlO,mass,(m i hi).1,(m i hi).2]
 rfl
theorem jcc
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,6450<=k/\∃j,b.wzP f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.wlO (some (x i))).wdp [y D i],by rw[wlO,uc7.qYp _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[wzP,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem jeS (i:I) (hi:i∈Z₀):
 ∃j,b.wzP f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 10500:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem jA4 (i:I) (hi:i∈J60 D t):
 ∃j,b.wzP f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def zJw (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.wlO v).credit i
theorem jbn (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U):
 b.reward M i <= b.zJw M i + 8250*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 8250 else 0)<=8250*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward zJw
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.zCb D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.mark j inR
   have p:=bd i hi
   change (b.d (some (x j))).scored i [y D j] at sc
   rw[uc7.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:wks D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact ((b.mark13 j (a.clear j (by omega))).1 three).2.2 i hi sc
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.zCb D v k/\d.scored i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[wfr (Option.some.inj (hu.symm.trans hl))]
 have lim:8250*Uv.card<=(if v∈V then 8250 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 8250,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.scored i k then uc7.zrM d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.zrM
 by_cases sc:d.scored i k<;>by_cases goal:uc7.zCb D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split)<;>omega
def zEv (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.wlO none).ugd i
 | some v=>(b.wlO (some v)).ugd i+ukJ T 10500 v+ukJ (J60 D t) 20000 v
theorem jEz (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.zEv T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.wlO (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[zEv,uc7.ugd,uc7.wmR,d,ukJ,no] at h
theorem jwH (M:Finset L)
 (h:wtF (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.funds M:=by
  unfold funds
  rw[wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=jxq h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem jCR (T:Finset I) (i:K):
 b.zJw M i+5*(10500*T.card+20000*ucL D t)<=
  5*(b.zEv T i none+∑v∈M,b.zEv T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.wlO v).ws9 i)
 rw[<-Finset.mul_sum,wg4 M (fun v=>(b.wlO v).ugd i)] at z
 change b.zJw M i<=_ at z
 simp only[zEv,Finset.sum_add_distrib,u47 _ w.grid]
 change _<=5*((b.wlO none).ugd i+
   ((∑v∈M,(b.wlO (some v)).ugd i)+10500*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
abbrev woh (M:Finset L):=zz8 (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B-> L}
theorem xii
 (p:b.wib f h u₀ u₁ M i z A T)
 (check:Meets (b.wzP f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.zEv T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.wlO v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.wlO v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[zEv,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.xmc _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.wlO (some (x m))).ugd i=0:=by
    apply uc7.xmc
    rw[dry]
    exact uc7.blank.wl6 (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem jtO (N:Motion L (b.woh M)) (m:N.m=2000)
 (p:b.wib f h u₀ u₁ M i z A T)
 {c:Col (b.woh M)-> L}
 (check:Meets (b.wzP f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.woh M).W<b.zJw M i+5*(10500*T.card+20000*ucL D t+2000*G.natDegree)):
 wer c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.zEv T i)
  (fun x hx e=>ex x (b.jEz T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.xii f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.xii f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.jCR w T i
 rw[m]
 omega
end
section
def zVH (M:Finset L):Prop:=
 wtF (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem jqH (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:wrB D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476820<=good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.zVH M/\5*(b.woh M).W<b.zJw M i+5*(10500*l+20000*ucL D t+2000*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.zcJ w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine jgO (a:=(S i).natDegree) ps wf (wvs D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.Fbw a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[wkd,cover] at er
 unfold N47.H at er
 have sw:=b.jbn (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def xmr (q:ℕ):CapWitness:=
 ⟨true,1147,9828572482,140,113,428132,11776476672,(if q=1 then 21602952002 else 37318755251),0,0⟩
theorem jDF {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (disj:Disjoint z0 z1)
 (h:W+1950*z0.card+6000*z1.card<=12450*1476820+300036000)
 (k0:∀i∈z0,10500<=v i) (k1:∀i∈z1,6450<=v i) (k2:∀i:I,i∉z0->i∉z1->12450<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6225:ℤ)*((T.card:ℤ)-1476820)<=300036000:=by
 have lb (i:I):12450<=v i+(if i∈z0 then 1950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 1950 else 0)<=1950*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 1950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem xj4 {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K-> K[X]} {Az:K->Finset I}
 (ok:b.zVH M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=17653)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*364799000)
 (wt:ubm Q wY<=(b.woh M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10500<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6450<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->12450<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have sz:ubm Q wY<=21500000000:=wt.trans (jhH ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+1950*z0.card+6000*(ugf D t).card<=12450*1476820+300036000:=by
  rw[z0c]
  change ubm Q wY<=zei _ _ _ _ _ _ at wt
  clear*-wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 6225 17653 (q*364799000) 21500000000 300036000
   (xmr q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>jDF (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" =>Polynomial.X
section
def uuf (F n j r reg n3:ℕ):ℕ:=
 (6172165259*0xe8d4a51000+1233005*F+0xbd44950603280*n+
  0x2fbdeafbce5080*j+0xda32d82c4580*r-
  989046380000000*reg-0x6f91d786c5f80*n3)/0xe8d4a51000
def jPG (F n j r reg n3:ℕ):Box:=⟨1048575,uuf F n j r reg n3,16228,381586166,by decide⟩
structure ziW (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 motion:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:uuf F n j r reg n3+2950*n+6000*(n1-j)<=11430*1476820+285914400
theorem uBYM {F n j r k reg n3 n1:ℕ} (h:ziW F n j r k reg n3 n1):uuf F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhv (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=uuf F n j r reg n3
 0xe8d4a51000*L+989046380000000*reg+0x6f91d786c5f80*n3 <=
   6172165259*0xe8d4a51000+1233005*F+0xbd44950603280*n+
   0x2fbdeafbce5080*j+0xda32d82c4580*r/\
 6172165259*0xe8d4a51000+1233005*F+0xbd44950603280*n+
   0x2fbdeafbce5080*j+0xda32d82c4580*r <
   0xe8d4a51000*(L+1)+989046380000000*reg+0x6f91d786c5f80*n3:=by
 dsimp only
 set S:=6172165259*0xe8d4a51000+1233005*F+0xbd44950603280*n+
   0x2fbdeafbce5080*j+0xda32d82c4580*r
 have hs:989046380000000*reg+0x6f91d786c5f80*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-989046380000000*reg-0x6f91d786c5f80*n3+989046380000000*reg+0x6f91d786c5f80*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-989046380000000*reg-0x6f91d786c5f80*n3) 0xe8d4a51000
 have hd2:=Nat.lt_div_mul_add (a:=S-989046380000000*reg-0x6f91d786c5f80*n3) (b:=0xe8d4a51000) (by decide)
 unfold uuf
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHV {F n j r k reg n3 n1:ℕ} (h:ziW F n j r k reg n3 n1):
 F<=0x31bced02db0000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhv F n j r reg n3 many).2
 omega
theorem uCC8 {F n j r k reg n3 n1 A:ℕ} (h:ziW F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    0x15e8d9c5f0cd2f6da2a0*(n1-j)+
    (3*(381586166+1)*0x9b3084b9bae0+2500000*11429*11430*11431)*reg+
    (3*(381586166+1)*0xe30a8b39d040+2500000*17329*17330*17331)*n3 <=
    3*(381586166+1)*100050*F+
    2500000*((3*(381586166+1)*8480*8481-8479*8480*8481)*n+
             (3*(381586166+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (we8 2790 (uuf F n j r reg n3+381586166*r+16228*k) 1048575)<
 Fintype.card (Col (jPG F n j r reg n3)):=by
 have c:=columns (jPG F n j r reg n3)
 simp only[jPG] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=uAhv F n j r reg n3 h56
 have hcap:1048575*2790<=uuf F n j r reg n3+381586166*r+16228*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2790 (uuf F n j r reg n3+381586166*r+16228*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable {i:ℕ}
section
open ug2
section
theorem uBlr {w n m v db dt du ix back j l g reg a h q F E boost:ℕ}
 (ps:uAZO ((w:ℤ)-5242874) n m v db dt du ix back j l g boost)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:50*q+boost<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+27150*1476820+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+27150*(l+j)) (degree:db<=g+a):
 ziW F n j db (db+dt+ix) reg v m/\
 5*uuf F n j db reg v<E+5*(8480*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain ⟨hlo,_⟩:=uAhv F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(0xe8d4a51000:ℤ)*(uuf F n j db reg v:ℤ)+989046380000000*reg+0x6f91d786c5f80*v <=
   6172165259*0xe8d4a51000+1233005*F+0xbd44950603280*n+
   0x2fbdeafbce5080*j+0xda32d82c4580*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uuf F n j db reg v:ℤ)+2950*n+6000*((m-j:ℕ):ℤ)<=11430*1476820+285914400:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+27150*1476820+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+27150*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+boost<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uuf F n j db reg v:ℤ)<E+5*(8480*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg boost]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def jK4 (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def u0k (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if jK4 D v k/\23350<=a.d.wt k then a.d.wt k-13350 else a.d.wt k
def urB (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0k a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0k
    split<;>omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem uA8c (D:ubN) (v:Option L) (k:List L):
 (a.urB D v).d.wt k <= a.d.wt k:=by
 change u0k a D v k<=a.d.wt k
 unfold u0k
 split<;>omega
theorem uCW5 (D:ubN) (v:Option L) (k:List L):
 (a.urB D v).wdp k <= a.wdp k:=by
 have h:=a.uA8c D v k
 unfold wdp scale
 omega
theorem uBP1 (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.urB D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.wmR i) fun k _=>a.uCW5 D v k
theorem VVq {i:I} (hi:D.k i=2\/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:23350<=t):
 (a.urB D (some (x i))).wdp [y D i]=scale (t-13350):=by
 have h:jK4 D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0k a D (some (x i)) [y D i])=_
 rw[u0k,hw,ite_eq_left ⟨h,ht⟩]
theorem uA8s {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.urB D (some (x i))).wdp [y D i]=scale (a.d.wt [y D i]-13350):=by
 have h:jK4 D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0k a D (some (x i)) [y D i])=_
 rw[u0k,ite_eq_left ⟨h,by omega⟩]
theorem qCX (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT ((a.urB D v).wdp k) 381586166))<=3*(381586166+1)*100050*(a.d.wt k)^2:=by
 exact ((a.urB D v).wmp 381586166 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8c D v k) _))
theorem FAn (D:ubN) (v:Option L):
 2500000*(6*(a.urB D v).uf3 381586166)<=3*(381586166+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.qCX D v hj
theorem uDP2 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.urB D v).wdp k=11430):
 2500000*(6*(a.urB D v).uf3 381586166)+
  (3*(381586166+1)*0x9b3084b9bae0+2500000*11429*11430*11431)<=
  3*(381586166+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urB D v).wdp j) 381586166)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.qCX D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 11430 381586166 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQA (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.urB D v).wdp k=17330):
 2500000*(6*(a.urB D v).uf3 381586166)+
  (3*(381586166+1)*0xe30a8b39d040+2500000*17329*17330*17331)<=
  3*(381586166+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urB D v).wdp j) 381586166)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.qCX D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 17330 381586166 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPu (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.urB D (some (x i))).uf3 381586166)+0x15e8d9c5f0cd2f6da2a0<=
  3*(381586166+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.urB D v).wdp k) 381586166))+0x15e8d9c5f0cd2f6da2a0<=
      3*(381586166+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.urB D (some (x i))).wdp [y D i]) 381586166))+_<=_
  rw[a.uA8s hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-13350)=b-2670:=by change scale (a.d.wt k-13350)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 5430 381586166 (by decide)
   rw[show (8100:ℕ)-2670=5430 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2670=5431+q by omega]
   have h1:=xs5 (5431+q) 381586166
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urB D v).wdp j) 381586166)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.qCX D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev zF1 (v:Option L):uc7:=(b.d v).urB D v
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
def us4 (M:Finset L):b.zkb M->Center L:=
 Sum.elim (fun z=>(b.zF1 z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 8480)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVX (M:Finset L):
 ug2.wk0 381586166 (b.us4 f h u₀ u₁ M)=
   (∑v∈places M,(b.zF1 v).uf3 381586166)+
   Z₀.card*Fintype.card (TriangleT 8480 381586166)+
   ucL D t*Fintype.card (TriangleT 20000 381586166):=by
 rw[ug2.wk0,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.us4 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.zF1 x.val).wdp y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us4 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=8480:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.us4 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.zF1 x_1.val).wdp x_2.val) 381586166))=
   ∑v∈places M,(b.zF1 v).uf3 381586166:=by
  rw[<-Finset.sum_coe_sort (places M) (fun v=>(b.zF1 v).uf3 381586166)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.zF1 i.val).wdp k) 381586166))
 rw[hL]
include w
theorem uDJ7 (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈places M,(b.zF1 v).uf3 381586166))+
  (3*(381586166+1)*0x9b3084b9bae0+2500000*11429*11430*11431)*(regular D).card+
  (3*(381586166+1)*0xe30a8b39d040+2500000*17329*17330*17331)*D.n3+
  0x15e8d9c5f0cd2f6da2a0*(ugf D t).card <=
  3*(381586166+1)*100050*b.funds M:=by
 let Creg:=3*(381586166+1)*0x9b3084b9bae0+2500000*11429*11430*11431
 let C3:=3*(381586166+1)*0xe30a8b39d040+2500000*17329*17330*17331
 let C1:ℕ:=0x15e8d9c5f0cd2f6da2a0
 let R1:=(ugf D t).image (fun i=>some (x i))
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR1:R1⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=wfr (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>wfr (Option.some.inj g))
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.zF1 v).uf3 381586166))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[funds,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases live:v∈R1
 ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp live
  obtain ⟨hi1,ht⟩:=(Finset.mem_filter.mp hi).2
  have nv:some (x i)∉R:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have n3:some (x i)∉R3:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=wfr (Option.some.inj he)
   subst j
   have hne:=(Finset.mem_filter.mp hj).2
   clear*-hi1 hne
   omega
  have yes:some (x i)∈R1:=Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp only[nv,n3,yes,ite_true,ite_false,Nat.add_zero]
  obtain ⟨hk,hw,_⟩:=(b.mark13 i ht).2 hi1
  exact (b.d _).uDPu D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).uDP2 D (some (x i)) mi mw ((b.d (some (x i))).VVq (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear*-hk3;omega))).1 hk3
   exact (b.d (some (x i))).uDQA D (some (x i)) mi mw ((b.d (some (x i))).VVq (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).FAn D v
theorem uC9I (cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i<=3) (zn:Z₀.card=D.n0)
 (a:ziW (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=jPG (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.wk0 B.T (b.us4 f h u₀ u₁ M)+
  Fintype.card (we8 2790 (B.W+381586166*r.natDegree+16228*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC8 a (wvs D)
 dsimp only[jPG]
 rw[b.uBVX,zn]
 have sv:=b.uDJ7 w cl kcap
 have htn:=uk8 8480 381586166 (by decide)
 have htj:=uk8 20000 381586166 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 8480 381586166))+D.n0*((8480-1)*8480*(8480+1))=D.n0*(3*8480*(8480+1)*(381586166+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 8480 381586166))+D.n0*((8480-1)*8480*(8480+1))
      = D.n0*(6*Fintype.card (TriangleT 8480 381586166)+(8480-1)*8480*(8480+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 381586166))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(381586166+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 381586166))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 381586166)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO4
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.us4 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 11430:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).VVq (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us4,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,zF1,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOw
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us4 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 17330:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).VVq (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us4,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,zF1,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOo
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,5430<=k/\∃j,b.us4 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.zF1 (some (x i))).wdp [y D i],by rw[zF1,uc7.uA8s _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us4,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOg (i:I) (hi:i∈Z₀):
 ∃j,b.us4 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 8480:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPC (i:I) (hi:i∈J60 D t):
 ∃j,b.us4 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8f (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.zF1 v).credit i
theorem uDHr (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U):
 b.reward M i <= b.u8f M i + 13350*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 13350 else 0)<=13350*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward u8f
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.jK4 D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.mark j inR
   have p:=bd i hi
   change (b.d (some (x j))).scored i [y D j] at sc
   rw[uc7.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:wks D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact ((b.mark13 j (a.clear j (by omega))).1 three).2.2 i hi sc
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.jK4 D v k/\d.scored i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[wfr (Option.some.inj (hu.symm.trans hl))]
 have lim:13350*Uv.card<=(if v∈V then 13350 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 13350,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.scored i k then uc7.u0k d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0k
 by_cases sc:d.scored i k<;>by_cases goal:uc7.jK4 D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split)<;>omega
def u5j (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.zF1 none).ugd i
 | some v=>(b.zF1 (some v)).ugd i+ukJ T 8480 v+ukJ (J60 D t) 20000 v
theorem uCTN (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5j T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.zF1 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5j,uc7.ugd,uc7.wmR,d,ukJ,no] at h
theorem uBTE (M:Finset L)
 (h:ziW (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.funds M:=by
  unfold funds
  rw[wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=uCHV h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjH (T:Finset I) (i:K):
 b.u8f M i+5*(8480*T.card+20000*ucL D t)<=
  5*(b.u5j T i none+∑v∈M,b.u5j T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.zF1 v).ws9 i)
 rw[<-Finset.mul_sum,wg4 M (fun v=>(b.zF1 v).ugd i)] at z
 change b.u8f M i<=_ at z
 simp only[u5j,Finset.sum_add_distrib,u47 _ w.grid]
 change _<=5*((b.zF1 none).ugd i+
   ((∑v∈M,(b.zF1 (some v)).ugd i)+8480*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L->List L-> L[X]) (u₀ u₁:I-> K)
abbrev zhB (M:Finset L):=jPG (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B-> L}
theorem uBAf
 (p:b.wib f h u₀ u₁ M i z A T)
 (check:Meets (b.us4 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5j T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.zF1 v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.zF1 v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5j,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.uBP1 _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.zF1 (some (x m))).ugd i=0:=by
    apply uc7.uBP1
    rw[dry]
    exact uc7.blank.wl6 (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhO (N:Motion L (b.zhB M)) (m:N.m=2790)
 (p:b.wib f h u₀ u₁ M i z A T)
 {c:Col (b.zhB M)-> L}
 (check:Meets (b.us4 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.zhB M).W<b.u8f M i+5*(8480*T.card+20000*ucL D t+2790*G.natDegree)):
 wer c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5j T i)
  (fun x hx e=>ex x (b.uCTN T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAf f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAf f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjH w T i
 rw[m]
 omega
end
section
def VOz (M:Finset L):Prop:=
 ziW (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGe (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:za3 D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476820<=good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.VOz M/\5*(b.zhB M).W<b.u8f M i+5*(8480*l+20000*ucL D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.zcJ w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBlr (a:=(S i).natDegree) ps wf (wvs D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.Fbw a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[wkd,cover] at er
 unfold N47.H at er
 have sw:=b.uDHr (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def FSn (q:ℕ):CapWitness:=
 ⟨true,1093,10268657817,134,117,428128,11223198128,(if q=1 then 21489758793 else 37369008106),0,0⟩
theorem uBkb {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (disj:Disjoint z0 z1)
 (h:W+2950*z0.card+6000*z1.card<=11430*1476820+285914400)
 (k0:∀i∈z0,8480<=v i) (k1:∀i∈z1,5430<=v i) (k2:∀i:I,i∉z0->i∉z1->11430<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5715:ℤ)*((T.card:ℤ)-1476820)<=285914400:=by
 have lb (i:I):11430<=v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)<=2950*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem Vrc {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K-> K[X]} {Az:K->Finset I}
 (ok:b.VOz M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=16228)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*381586166)
 (wt:ubm Q wY<=(b.zhB M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,8480<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,5430<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->11430<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 have sz:ubm Q wY<=21500000000:=wt.trans (uBYM ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+2950*z0.card+6000*(ugf D t).card<=11430*1476820+285914400:=by
  rw[z0c]
  change ubm Q wY<=uuf _ _ _ _ _ _ at wt
  clear*-wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 5715 16228 (q*381586166) 21500000000 285914400
   (FSn q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkb (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
