import ProximityPrize.SubmissionBinaryLower.FourthPrRate48
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 800000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO.Equiv
open unc uez jZ
variable (u:v.Equiv w)
variable {B:K->K[X]}{U V:K[X]}{W:Finset K}
open Ns Ns.ME Ns.ME.UM TK ug2
open ugW (amh VH aum)
local notation "L" => AlgebraicClosure K
variable {A R:K->K[X]}{a b c i l:K}{n:ℕ}{o:L}
lemma hIB(h:u.umI A R a i)(j:u.umI A R b l)
 (q:i≠l->n+ME.ord o (p.r u.z)<=ME.ord o (dif A R i l)):
 u.avV a b≠0->n<=ME.ord o (u.avV a b):=by
 intro g
 obtain⟨_,d,pa,sa⟩:=h
 obtain⟨_,e,pb,sb⟩:=j
 have c:=u.hIC pa sa pb sb
 have f:(d*e)*dif A R i l≠0:=c ▸ mul_ne_zero u.hz.rn g
 have m:i≠l:=by
  rintro rfl
  exact right_ne_zero_of_mul f (by rw[dif,CharTwo.add_self_eq_zero])
 have k:=congrArg (ME.ord o) c
 rw[ME.a9a o (mul_ne_zero u.hz.rn g),ME.a9a o f] at k
 have:=q m
 omega
lemma hID(e:q=1\/q=2)(c:u.umI A R a i)(d:u.umI A R b l)
 (f:0<n)(g:i≠l->n<=width R v.t (SK v u.z) i l-(dif A R i l).natDegree):
 u.avV a b≠0->(u.avV a b).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree:=by
 by_cases h:a=b
 ·subst b
  rw[u.edU,sub_self,sub_self,map_zero,zero_mul,add_zero]
  exact fun z=>False.elim (z rfl)
 exact u.lvt e c d h f g
lemma m0x(d:a∈u.V)
 (j:u.avV a b≠0->(u.avV a b).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree)
 (f:u.avV a c≠0->(u.avV a c).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree):
 (X:L[X])^n∣umM ((uhC (fun y=>y^q) w.P a b c).map TK.ι) none:=by
 apply UM.jWa
 intro g
 have e:=mul_ne_zero (u.dn d) g
 have h:(u.denom a*uhC (fun y=>y^q) w.P a b c).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree:=by
  rw[u.hTY] at e ⊢
  by_cases z:u.avV a b=0
  ·rw[z,mul_zero,sub_zero] at e ⊢
   exact(Nat.add_le_add_right (natDegree_C_mul_le _ _) _).trans (f (right_ne_zero_of_mul e))
  have k:=(Nat.add_le_add_right (natDegree_C_mul_le (c^q-a^q) _) _).trans (j z)
  by_cases t:u.avV a c=0
  ·rw[t,mul_zero,zero_sub,natDegree_neg]
   exact k
  have l:=(Nat.add_le_add_right (natDegree_C_mul_le (b^q-a^q) _) _).trans (f t)
  exact(Nat.add_le_add_right (natDegree_sub_le _ _) _).trans (by omega)
 rw[natDegree_mul (u.dn d) g,denom,natDegree_mul (u.good _ d).rn v.tn] at h
 rw[u.abl a d] at h
 omega
lemma m06(z:q=1\/q=2)(s:aly u g B)
 (k:a∈u.V)(D:a≠b)(H:0<n)(E:VH o (p.r a)≠0)
 (j:u.avV a b≠0->n<=ME.ord o (u.avV a b))
 (m:u.avV a c≠0->n<=ME.ord o (u.avV a c)):
 (X:L[X])^n∣umM ((uhC (fun y=>y^q) w.P a b c).map TK.ι) (some o):=by
 have G:VH o v.t≠0:=by
  have e:=((amh _ _).mp (u.dHz z s D)) o
  rw[u.det_id,map_mul] at e
  refine e.resolve_right ?_
  intro h
  have:=j (fun t=>right_ne_zero_of_mul h (by rw[t,map_zero]))
  rw[ME.ord_zero (right_ne_zero_of_mul h)] at this
  omega
 have f:VH o (u.denom a)≠0:=by rw[denom,map_mul];exact mul_ne_zero E G
 have d (x:K)(h:u.avV a x≠0->n<=ME.ord o (u.avV a x)):
  (X-C o)^n∣(u.avV a x).map TK.ι:=by
  by_cases e:u.avV a x=0
  ·simp[e]
  exact(le_rootMultiplicity_iff (ME.mapped e)).mp (h e)
 apply UM.lOV
 intro l
 have A:n<=ME.ord o (u.denom a*uhC (fun y=>y^q) w.P a b c):=by
  apply(le_rootMultiplicity_iff (ME.mapped (mul_ne_zero (u.dn k) l))).mpr
  rw[u.hTY,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul]
  exact dvd_sub (dvd_mul_of_dvd_right (d c m) _) (dvd_mul_of_dvd_right (d b j) _)
 rwa [ME.a9a o (mul_ne_zero (u.dn k) l),ME.ord_zero f,zero_add] at A
end HE.Iu.NO.Equiv
end
end ubr
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO.Equiv
open unc uez jZ
variable (u:v.Equiv w)
variable {B:K->K[X]}{U V:K[X]}{W:Finset K}
open Ns Ns.ME Ns.ME.UM TK ug2
open ugW (amh VH aum)
local notation "L" => AlgebraicClosure K
variable {A R:K->K[X]}{a b c i l:K}{n:ℕ}{o:L}
section
lemma lMQ(e:u.umI A R a i)
 {k:I}(h:k∈uff D (A i) (R i*v.t) v.t):
 k∈uff D (u.ac3 a) (u.denom a) v.t:=by
 obtain⟨_,d,ha,hb⟩:=e
 obtain⟨m,t,y⟩:=Finset.mem_filter.mp h
 refine Finset.mem_filter.mpr ⟨m,t,?_⟩
 rw[ha,denom,hb,mul_assoc,eval_mul,y]
 simp only[eval_mul]
 ring
lemma mjs(x:Pin f w g P Az)(o:q=1\/q=2)(n:aly u g B)
 (b:∀y∈W,u.aiQ B g y)(s:6<=W.card)
 (e:u.umI A R a i){k:I}
 (c:1<=(x.d u.z u.hz.mem).D.k k)
 (j:k∈uff (x.d u.z u.hz.mem).D (A i) (R i*v.t) v.t):
 (w.P a).eval (BinaryIRSProfile.domain k)=u₀ k+a^q*u₁ k:=by
 let d:=x.d u.z u.hz.mem
 obtain⟨_,t,r⟩:=Finset.mem_filter.mp (u.lMQ e j)
 have C (y:K)(h:y∈W):(u.denom y).eval (BinaryIRSProfile.domain k)≠0:=by
  rw[denom,eval_mul];exact mul_ne_zero (usH (b _ h).sn k) t
 have m:(u.denom u.z).eval (BinaryIRSProfile.domain k)≠0:=by
  rw[denom,eval_mul];exact mul_ne_zero (usH n.rn k) t
 have l:1<=g.k k:=by rw[<-d.orders];exact c
 have h:=u.dNR x o (fun y h=>(b y h).mem) s k l C m a
 have p:(u.denom u.z).eval (BinaryIRSProfile.domain k)*(w.P a).eval (BinaryIRSProfile.domain k)+
  (v.u u.z a).eval (BinaryIRSProfile.domain k)=
  (u₀ k+u.z^q*u₁ k)*(u.denom a).eval (BinaryIRSProfile.domain k):=by
  rw[ac3,eval_add,eval_mul,d.received] at r
  exact r
 apply mul_left_cancel₀ m
 rw[mul_comm _ (u₀ k+a^q*u₁ k),<-h,mul_comm _ (u₀ k+u.z^q*u₁ k),<-p,add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma l2C{a:Finset K}{Z₀:Finset I}{r t m h:K[X]}{s:ℕ}
 (b:UM a D A R r t m h s Z₀){k:I}(f:k∈Ns.regular D)
 (g:i∈a)(c:(b.d (some (TK.x k))).af0 i [TK.y D k]):
 k∈uff D (A i) (R i*t) t:=by
 obtain⟨_,hw,p⟩:=b.HO k f
 have e:=p i g
 by_contra j
 have l:k∉uff D (A i) (R i*t) t\Z₀:=fun h=>j (Finset.mem_sdiff.mp h).1
 norm_num[KA.value,c,hw,avJ,flag,l] at e
end
section
local notation "μ" => TK.ι
variable {M:Finset L}{Z₀:Finset I}{E H:Finset K}{G:K[X]}{ρ:K->K}
section
lemma u14{a:K}{k:I}(b:(w.P a).eval (BinaryIRSProfile.domain k)=u₀ k+a^q*u₁ k):
 ((w.P a).map μ).eval (TK.x k)=μ (u₀ k)+μ (a^q)*μ (u₁ k):=by
 rw[TK.x,eval_map_apply,b,map_add,map_mul]
lemma lZr(S:q=1\/q=2)(ch:aly u g B)
 (b:UM H D A R (p.r u.z) v.t U G (SK v u.z) Z₀)
 (f:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))
 (N:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0)
 (s:Option L)(k:List L)(hs:s∈MA M)(hk:k∈(b.d s).d.keys):
 ∃d e:L[X],∀a∈E,(b.d s).af0 (ρ a) k->
   (X:L[X])^(((b.d s).blq k).card+1)∣umM ((w.P a).map μ) s-(d+C (μ (a^q))*e):=by
 have W:Function.Injective (fun a:K=>μ (a^q)):=by
  intro a b h
  by_contra F
  exact fuS S F (TK.ι.injective h)
 let q0 a:=a∈E/\(b.d s).af0 (ρ a) k
 let n:=((b.d s).blq k).card+1
 obtain⟨d,e,match0⟩:=m04 _ (fun a=>umM ((w.P a).map μ) s) q0 n W (by
  rintro a i j ⟨O,sa⟩ ⟨hi,si⟩ ⟨Q,sj⟩ F
  rw[<-m05 (fun y=>y^q) w.P]
  have c (l:K)(sl:(b.d s).af0 (ρ l) k):n<=(b.d s).cnt (ρ a) (ρ l):=
   (b.d s).fTD hk sa sl
  have m:=f a O
  have T:=f i hi
  have V:=f j Q
  have nn:0<n:=Nat.succ_pos _
  cases s with
  | none=>
   apply u.m0x m.2.1
   ·exact u.hID S m.2 T.2 nn (fun h=>(c i si).trans (b.inp _ m.1 _ T.1 h))
   exact u.hID S m.2 V.2 nn (fun h=>(c j sj).trans (b.inp _ m.1 _ V.1 h))
  | some o=>
   have hm:o∈M:=by simpa [MA] using hs
   have rn:=N a O o (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,k,hk⟩))
   have on (j:K)(Q:j∈H)(h:ρ a≠j):
    (b.d (some o)).cnt (ρ a) j+ME.ord o (p.r u.z)<=ME.ord o (dif A R (ρ a) j):=by
    by_cases J:o∈Finset.univ.image TK.x
    ·obtain⟨k,_,rfl⟩:=Finset.mem_image.mp J
     exact b.atp k _ m.1 _ Q h
    exact(b.out _ J).2.2 _ m.1 _ Q h
   apply u.m06 S ch m.2.1 F nn rn
   ·exact u.hIB m.2 T.2 (fun h=>(Nat.add_le_add_right (c i si) _).trans (on _ T.1 h))
   exact u.hIB m.2 V.2 (fun h=>(Nat.add_le_add_right (c j sj) _).trans (on _ V.1 h)))
 exact⟨d,e,fun a O sa=>match0 _ ⟨O,sa⟩⟩
end
section
def egJ(D:kA)(t:K[X])(k:I):Prop:=
 D.k k=2\/(t.eval (BinaryIRSProfile.domain k)≠0/\(D.k k=1\/D.k k=3))
lemma u5D(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
 (i:∀y∈W,u.aiQ B g y)(sz:6<=W.card)
 (b:UM H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (SK v u.z) Z₀)
 (c:∀a∈E,ρ a∈H/\u.umI A R a (ρ a))
 (n:∀a∈E,∀o∈b.uks M,VH o (p.r a)≠0):
 ∃d e:Option L->List L->L[X],
  (∀k:I,egJ (x.d u.z u.hz.mem).D v.t k ->
    d (some (TK.x k)) [TK.y (x.d u.z u.hz.mem).D k]=C (μ (u₀ k)) /\
    e (some (TK.x k)) [TK.y (x.d u.z u.hz.mem).D k]=C (μ (u₁ k))) /\
  ∀a∈E,b.fw1 d e M (ρ a) (μ (a^q)) ((w.P a).map μ):=by
 let D:=(x.d u.z u.hz.mem).D
 have wa (s:Option L)(k:List L):
  ∃d e:L[X],(∀j:I,egJ D v.t j->s=some (TK.x j)->k=[TK.y D j]->
    d=C (μ (u₀ j))/\e=C (μ (u₁ j))) /\
    (s∈MA M->k∈(b.d s).d.keys->∀a∈E,(b.d s).af0 (ρ a) k->
     (X:L[X])^(((b.d s).blq k).card+1)∣umM ((w.P a).map μ) s-(d+C (μ (a^q))*e)):=by
  by_cases m:∃j:I,egJ D v.t j/\s=some (TK.x j)/\k=[TK.y D j]
  ·obtain⟨j,T,rfl,rfl⟩:=m
   refine⟨C (μ (u₀ j)),C (μ (u₁ j)),?_,?_⟩
   ·intro l _ eq _
    have:=aer (Option.some.inj eq)
    subst l
    exact⟨rfl,rfl⟩
   intro _ _ a N h
   have F:j∈uff D (A (ρ a)) (R (ρ a)*v.t) v.t:=by
    rcases T with h2|⟨V,h1|h3⟩
    ·exact l2C b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩) (c a N).1 h
    ·exact((b.alK j V).2 h1).2.2 _ (c a N).1 h
    ·exact((b.alK j V).1 h3).2.2 _ (c a N).1 h
   have Q:1<=D.k j:=by rcases T with h2|⟨_,h1|h3⟩<;>omega
   have V:=u.mjs x hq ch i sz (c a N).2 Q F
   rw[KA.uoA,Finset.card_empty,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,
     eval_sub,umM,taylor_eval,zero_add,u14 V]
   simp
  have S (d e:L[X]):
   ∀j:I,egJ D v.t j->s=some (TK.x j)->k=[TK.y D j]->
    d=C (μ (u₀ j))/\e=C (μ (u₁ j)):=
   fun j T O J=>False.elim (m ⟨j,T,O,J⟩)
  by_cases ok:s∈MA M/\k∈(b.d s).d.keys
  ·obtain⟨d,e,p⟩:=u.lZr hq ch b c n s k ok.1 ok.2
   exact⟨d,e,S _ _,fun _ _=>p⟩
  exact⟨0,0,S _ _,fun O J=>False.elim (ok ⟨O,J⟩)⟩
 choose d e HO cert using wa
 exact⟨d,e,fun k J=>HO _ _ k J rfl rfl,fun a N s O k J=>cert _ _ O J _ N⟩
end
end
end HE.Iu.NO.Equiv
end
end ubr
end
section
set_option maxHeartbeats 450000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO.Equiv
open unc uez jZ
variable (u:v.Equiv w)
variable {B:K->K[X]}{U V:K[X]}{W:Finset K}
open Ns Ns.ME Ns.ME.UM TK ug2
open ugW (amh VH aum)
local notation "L" => AlgebraicClosure K
variable {A R:K->K[X]}{a b c i l:K}{n:ℕ}{o:L}
local notation "μ" => TK.ι
variable {M:Finset L}{Z₀:Finset I}{E H:Finset K}{G:K[X]}{ρ:K->K}
lemma mgl{z:K}{A:K[X]}{T:Finset I}(d:Hz g z A T)(i:I)
 (zero:d.D.k i=0):¬upD.val d.D i (d.D.y i):=by
 intro e
 have c:=ftP d i
 rw[zero,mul_zero,zero_add,bu1,bos,uul,uul] at c
 let a:=BinaryIRSProfile.domain i
 let b:=d.D.y i
 have m (F:BiPoly K)(h:(F.map (evalRingHom a)).eval b=0):
  Oi (tU a b F) 1:=by
  intro j k l
  obtain rfl:j=0:=by omega
  obtain rfl:k=0:=by omega
  have v:(F.eval (C b)).comp (C a+X)=(tU a b F).coeff 0:=by
   rw[coeff_zero_eq_eval_zero]
   unfold tU
   rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
   have g:=(Polynomial.eval_map_apply (f:=compRingHom (C a+X)) (p:=F) (C b)).symm
   simpa only[coe_compRingHom,C_comp] using g
  rw[<-v,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,upD.bnp,eval_C,h]
 exact c.elim (fun n=>n (m _ e.1)) (fun n=>n (m _ e.2))
lemma lNH(D:kA)(i:I)(P Q:K[X])(c:K)
 (n:Q.eval (BinaryIRSProfile.domain i)≠0)
 (b:P.eval (BinaryIRSProfile.domain i)=c*Q.eval (BinaryIRSProfile.domain i))
 (d:alz D P Q=0)(e:0<ME.ord (TK.x i) (acq D P Q)):
 upD.val D i c:=by
 let a:=BinaryIRSProfile.domain i
 have v:(acq D P Q).eval a=0:=by
  by_contra g
  have j:VH (TK.x i) (acq D P Q)≠0:=by
   rw[aum,TK.x,eval_map_apply]
   exact fun h=>g (TK.ι.injective (h.trans (map_zero μ).symm))
  exact(Nat.ne_of_gt e) (ME.ord_zero j)
 have y:(liftF D P Q).eval a=0:=by
  have h:=congrArg (Polynomial.eval a) d
  rw[alz,eval_add,eval_mul,eval_mul,v,mul_zero,add_zero,eval_zero] at h
  exact(mul_eq_zero.mp h).resolve_left n
 change P.eval a=c*Q.eval a at b
 have h:(acq D P Q).eval a=(Q.eval a)^4*(acq D (C c) 1).eval a:=by
  simp only[acq,eval_mul,eval_add,eval_pow,eval_C,eval_one,b]
  ring
 have f:(liftF D P Q).eval a=(Q.eval a)^5*(liftF D (C c) 1).eval a:=by
  simp only[liftF,eval_mul,eval_add,eval_pow,eval_C,eval_one,b]
  ring
 rw[f,cED,upD.bnp,eval_C] at y
 rw[h,bLE,upD.bnp,eval_C] at v
 exact⟨(mul_eq_zero.mp y).resolve_left (pow_ne_zero _ n),(mul_eq_zero.mp v).resolve_left (pow_ne_zero _ n)⟩
def u3o(x:Pin f w g P Az)(i:I)(z c:K):Prop:=
 (u.denom z).eval (BinaryIRSProfile.domain i)*c+(v.u u.z z).eval (BinaryIRSProfile.domain i)=
 (u₀ i+z^q*u₁ i)*(u.denom u.z).eval (BinaryIRSProfile.domain i)
lemma fvh(x:Pin f w g P Az)(r:q=1\/q=2)(i:I)(G:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0)
 (l:u.u3o x i a c)(o:u.u3o x i b c)(s:a≠b):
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
   (sub_ne_zero.mpr (fuS r s))
 have e:=(h u.z).mpr (by linear_combination m+(u.z^q-a^q)*j)
 have E:v.u u.z u.z=0:=by
  unfold NO.u
  rw[CharTwo.add_self_eq_zero,zero_mul]
 unfold u3o at e
 rw[E,eval_zero,add_zero,mul_comm (u₀ i+u.z^q*u₁ i)] at e
 rw[(x.d u.z u.hz.mem).received]
 exact mul_left_cancel₀ G e
