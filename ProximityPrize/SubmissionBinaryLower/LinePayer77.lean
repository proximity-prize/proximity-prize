import ProximityPrize.SubmissionBinaryLower.LevelExclude77
import ProximityPrize.SubmissionBinaryLower.LinePayer77PartReceipts
import ProximityPrize.SubmissionBinaryLower.LinePayer77PartContext
set_option Elab.async false
set_option linter.all false
noncomputable section
section PoleLines77
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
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
section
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
open ucD.uc3.udI.Pole77
open Line77
/-- Use a literal purchase at any upper endpoint. The bought height must
    cover the interpolation height, with the per-hit discount already paid. -/
theorem purchase77 (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all : ∀ a ∈ W,u.Admit B g a) (big:5000000000000000 ≤ W.card)
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (book:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros77 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 {T:Finset K} (sub:T ⊆ W) (low:W.card<=T.card+3007177325)
 (real : ∀ a ∈ T,ρ a ∈ H/\u.umI A R a (ρ a))
 (no : ∀ a ∈ W,¬ udl.Bill u x U (excess v u.z) a) :
 let D:=(x.d u.z u.hz.mem).D
 let r:=p.r u.z
 let ix:=excess v u.z
 ∀ {l₀ k₀ : ℚ},Endpoint D r v.t U ix l₀ k₀->
 ∀ {plan:Plan},plan.Valid->∀ {credit den amount:ℚ},0 < den->
  plan.amount (book.funds M) D.n0 D.n1 D.n3 (ucL D v.t) r.natDegree v.t.natDegree ix / plan.den
   <=amount / den->
  credit<=Ledger77.face ((D.W_F:ℚ)-5242874) D.n3 r.natDegree v.t.natDegree U.natDegree ix
   (ucL D v.t) l₀ k₀ G.natDegree book.l-plan.cut*(1476740-l₀-ucL D v.t)->
  Ledger77.Purchase D.n0 D.n1 (ucL D v.t) l₀ k₀ credit den amount plan.cl plan.m plan.head plan.budget->
  ∃ E ⊆ W,W.card ≤ E.card+5000000000000000/\
   FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 intro D r ix l₀ k₀ ep plan valid credit den amount hd height net ticket
 have pay:Offer plan D r v.t U G ix book.l (book.funds M) l₀ k₀:=by
  intro w bound
  rw [mul_comm] at bound
  have low:=((le_div_iff₀ valid.div).mpr bound).trans height
  obtain ⟨win,cost⟩:=ticket w (by rw [mul_comm];exact (le_div_iff₀ hd).mp low)
  exact ⟨by linear_combination win+2*net,cost⟩
 let d:=x.d u.z u.hz.mem
 have ct:=x.chart u.z u.hz.mem
 have tp:=u.qS5 x hq ch
 have sz:6<=W.card:=by omega
 have ha0:=(u.VrY x ch).1
 have bound:=avoidBound ground book ct (by clear * - ha0;omega)
 obtain ⟨F,hF,free⟩:=u.exceptional77 x hq ch
 obtain ⟨J,hJ,clear⟩:=poles77 p hq (book.uks M)
 let V:=T \ (F ∪ J)
 obtain ⟨inc,card,large⟩:=retain big sub low hF (hJ.trans bound)
 have st:V ⊆ T:=Finset.sdiff_subset
 have rep:=fun a (h:a ∈ V) => real a (st h)
 refine ⟨V,inc,card,u.pay77 x hq ch all sz graph book ground rep inc ?_ ?_ valid large ?_⟩
 ·intro y hy
  exact clear y (fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ h))
 ·intro y hy
  exact free y (fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ h))
 intro y hy
 obtain ⟨mem,real'⟩:=rep _ hy
 obtain ⟨deg,hits,lm⟩:=u.facts77 x hq ch all sz graph (inc hy) mem real'
 exact buy77 valid graph ground book ct tp (zeroCount77 d) ep mem _ _ deg hits lm (no y (inc hy)) pay
/-- At the point where uDK3 has selected the pole book, choose one work
    endpoint. A net purchase there covers the whole retained family. -/
theorem payer77 (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all : ∀ a ∈ W,u.Admit B g a) (big:5000000000000000 ≤ W.card)
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (book:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros77 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 {T:Finset K} (sub:T ⊆ W) (low:W.card<=T.card+3007177325)
 (real : ∀ a ∈ T,ρ a ∈ H/\u.umI A R a (ρ a))
 (no : ∀ a ∈ W,¬ udl.Bill u x U (excess v u.z) a) :
 let D:=(x.d u.z u.hz.mem).D
 let r:=p.r u.z
 let ix:=excess v u.z
 ∃ l k:ℚ,Endpoint D r v.t U ix l k/\Account D r v.t U G ix book.l (book.funds M) l k/\
  ∀ plan:Plan,plan.Valid->Offer plan D r v.t U G ix book.l (book.funds M) l k->
   ∃ E ⊆ W,W.card ≤ E.card+5000000000000000/\
    FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 let d:=x.d u.z u.hz.mem
 have ct:=x.chart u.z u.hz.mem
 have tp:=u.qS5 x hq ch
 have sz:6<=W.card:=by omega
 obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0<T.card by omega)
 obtain ⟨hi,ex⟩:=real _ ha
 obtain ⟨sd,ok,le⟩:=u.facts77 x hq ch all sz graph (sub ha) hi ex
 obtain ⟨l₀,k₀,ep⟩:=endpoint le (no a (sub ha))
 have start:=account graph ground book ct tp (zeroCount77 d) ep hi _ _ sd ok
 refine ⟨l₀,k₀,ep,start,?_⟩
 intro plan valid pay
 exact u.purchase77 x hq ch all big graph book ground sub low real no ep valid valid.div
  (le_refl _) (le_refl _) pay
/-- In the absence of a family payment all 31 scalar inequalities hold
    together at the selected upper endpoint. -/
theorem paymentRows77 (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all : ∀ a ∈ W,u.Admit B g a) (big:5000000000000000 ≤ W.card)
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (book:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros77 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 {T:Finset K} (sub:T ⊆ W) (low:W.card<=T.card+3007177325)
 (real : ∀ a ∈ T,ρ a ∈ H/\u.umI A R a (ρ a))
 (no : ∀ a ∈ W,¬ udl.Bill u x U (excess v u.z) a)
 (denied : ¬∃ E ⊆ W,W.card ≤ E.card+5000000000000000/\
  FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q)) :
 let D:=(x.d u.z u.hz.mem).D
 let r:=p.r u.z
 let ix:=excess v u.z
 ∃ l k:ℚ,Endpoint D r v.t U ix l k/\
  PaymentRows ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree v.t.natDegree U.natDegree ix
   (back49 D r v.t U+(U.natDegree+9*v.t.natDegree):ℕ) (ucL D v.t) l k (ukG v.t):=by
 obtain ⟨l,k,ep,a,done⟩:=u.payer77 x hq ch all big graph book ground sub low real no
 exact ⟨l,k,ep,closePaymentRows a (fun plan valid offer => denied (done plan valid offer))⟩
/-- Apply the 45 lower-endpoint inequalities before forgetting the
    mass in the existential argument of uDK2. -/
theorem billRows77 (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (pa:udK.ueG S 84 f.a) (all : ∀ a ∈ W,u.Admit B g a) (inj:Set.InjOn u.wes W)
 (hu:j.h u.z=U*V) (ur:U ∣ p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
 (room:v.t.natDegree+excess v u.z<=10000)
 (diag:let D:=(x.d u.z u.hz.mem).D
  uz2 (N47.H D) D.n0 D.n1 D.n3 (span D (p.r u.z) v.t (excess v u.z)))
 (tight:let D:=(x.d u.z u.hz.mem).D
  D.n0+D.n1+D.n3<=24100)
 (many:Count77.limit+1+4*v.t.natDegree < W.card)
 (bills : ∀ a ∈ W,udl.Bill u x U (excess v u.z) a) :
 LevelRows (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z):=by
 let d:=x.d u.z u.hz.mem
 have ct:=x.chart u.z u.hz.mem
 have tp:=u.qS5 x hq ch
 have sz:6<=W.card:=by unfold Count77.limit at many;omega
 have lm (y:K):udl.mass g Az y<=d.D.n0:=by
  rw [<- zeroCount77 d]
  exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have data:=u.zVQ x hq ch all sz inj hu ur hc (loss:=2241+d.D.n0+ucL d.D v.t) (by
  intro y hy
  have hits:=u.zU9 x hq ch all sz y hy
  rw [udl.xi5 (P:=P) (Az:=Az) (x.d y (all y hy).good.mem)] at hits
  have ht:(u.lost x y).card<=udl.mass g Az y+ucL d.D v.t:=hits
  have:=lm y
  omega)
 obtain ⟨ha,hb⟩:=u.VrY x ch
 obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
 have ready:=udI.uAhO ct (show excess v u.z<=10000 by omega) ha hb
 obtain ⟨o,w⟩:=fromBills (C:=zeros77 g) (l:=udl.mass g Az) ct tp (x.kcap u.z u.hz.mem)
  (by intro i hi;rw [d.orders];exact (Finset.mem_filter.mp hi).2) (zeroCount77 d)
  ready data (fun n => uhr.uAmf σ n (u.zCz x hq ch.rt) tp ct (u.uw8 x hq ch.rt pa tp))
  (fun _ _ _ _ ne => u.qBo hq ch ne) many bills (fun y hy => ⟨u.uxw x hq ch all sz y hy,lm y⟩)
 exact readoutRows o w (x.area u.z u.hz.mem) diag (by dsimp only at tight;exact_mod_cast tight)
private theorem sameTag77 {j:K} (ha:a∈u.V) (hi:i∈u.V)
 (tag:u.wes a=u.wes i) (cop:IsCoprime (A j) (R j))
 (pr:∃d:K[X],u.numer i=d*A j/\p.r i=d*R j):u.umI A R a j:=by
 obtain ⟨d,na,ra⟩:=pr
 have nd:d*R j≠0:=ra ▸ (u.good i hi).rn
 have dn:=left_ne_zero_of_mul nd
 have rn:=right_ne_zero_of_mul nd
 have e:=(u.tags ha hi).mp tag
 rw[denom,denom,ra,na] at e
 have z:u.numer a*R j=A j*p.r a:=by
  apply mul_left_cancel₀ (mul_ne_zero dn v.tn)
  linear_combination e
 have dvd:R j∣p.r a:=cop.symm.dvd_of_dvd_mul_left (by rw[<-z];exact dvd_mul_left _ _)
 obtain ⟨r,hr⟩:=dvd
 refine ⟨ha,r,?_,hr.trans (mul_comm _ _)⟩
 apply mul_right_cancel₀ rn
 rw[z,hr]
 ring
theorem select77 (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (big:5000000000000000<=W.card)
 (pa:udK.ueG S 84 f.a) (fib : ∀ {J:Finset K} {N:ℕ},
  (∀ y ∈ J,u.Admit B g y)->(J.image u.wes).card ≤ N->J.card ≤ N*105441+5)
 (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
 (room:v.t.natDegree+excess v u.z<=10000):
 ∃E⊆W,W.card<=E.card+3007177325/\∃(H:Finset K) (A R:K->K[X]) (G:K[X]) (ρ:K->K),
 udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) (2241+2097152)/\
 ∀a∈E,ρ a∈H/\u.umI A R a (ρ a):=by
 have pick (t:RatK) (h:t∈W.image u.wes):∃y∈W,u.wes y=t:=Finset.mem_image.mp h
 choose! rep sr er using pick
 let ρ:=fun a=>rep (u.wes a)
 let J:=W.image ρ
 have eq (a:K) (ha:a∈W):u.wes (ρ a)=u.wes a:=er _ (Finset.mem_image_of_mem _ ha)
 have sub:J⊆W:=by
  intro b hb
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
  exact sr _ (Finset.mem_image_of_mem _ ha)
 have inj:Set.InjOn u.wes J:=by
  intro b hb c hc h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hc
  rw[eq _ ha,eq _ hm] at h
  exact congrArg rep h
 have sz:6<=J.card:=by
  by_contra! small
  have se:W.image u.wes⊆J.image u.wes:=by
   intro t ht
   obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
   exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem ρ ha,eq _ ha⟩
  have k:=fib (N:=5) all
   ((Finset.card_le_card se).trans (Finset.card_image_le.trans (by omega)))
  omega
 have d:=u.zVQ x hq ch (W:=J) (fun y hy=>all _ (sub hy)) sz inj hu ur hc
  (loss:=2241+2097152) (by
   intro y hy
   have h:=Finset.card_le_univ (u.lost x y)
   rw[BinaryIRSProfile.card_index] at h
   omega)
 obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
 have tp:=u.qS5 x hq ch
 obtain ⟨H,sH,hH,A,R,G,graph,expr,_⟩:=uBAG77 (x.chart u.z u.hz.mem) tp
  (fun n=>uhr.uAmf σ n (u.zCz x hq ch.rt) tp (x.chart u.z u.hz.mem)
   (u.uw8 x hq ch.rt pa tp)) d (fun _ _ _ _ ne=>u.qBo hq ch ne)
 let E:=W.filter fun a=>ρ a∈H
 have sE:E⊆W:=Finset.filter_subset _ _
 have miss:(W\E).image u.wes⊆(J\H).image u.wes:=by
  intro t ht
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
  obtain ⟨m,n⟩:=Finset.mem_sdiff.mp ha
  exact Finset.mem_image.mpr ⟨ρ a,Finset.mem_sdiff.mpr
   ⟨Finset.mem_image_of_mem ρ m,fun h=>n (Finset.mem_filter.mpr ⟨m,h⟩)⟩,eq _ m⟩
 have cap:((W\E).image u.wes).card<=28520:=by
  apply (Finset.card_le_card miss).trans
  apply Finset.card_image_le.trans
  rw[Finset.card_sdiff_of_subset sH]
  omega
 have few:=fib (fun _ h=>all _ (Finset.mem_sdiff.mp h).1) cap
 rw[Finset.card_sdiff_of_subset sE] at few
 refine ⟨E,sE,by omega,H,A,R,G,ρ,graph,?_⟩
 intro a ha
 obtain ⟨ma,h⟩:=Finset.mem_filter.mp ha
 exact ⟨h,u.sameTag77 (all _ ma).mem (all _ (sub (sH h))).mem
  (eq a ma).symm (graph.cop _ h) (expr _ h)⟩
theorem nativeRows77 (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (big:5000000000000000<=W.card)
 (pa:udK.ueG S 84 f.a) (fib : ∀ {J:Finset K} {N:ℕ},
  (∀ y ∈ J,u.Admit B g y)->(J.image u.wes).card ≤ N->J.card ≤ N*105441+5)
 (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
 (room:v.t.natDegree+excess v u.z<=10000)
  (no : ∀ a ∈ W,¬ udl.Bill u x U (excess v u.z) a)
  (denied : ¬∃ E ⊆ W,W.card ≤ E.card+5000000000000000/\
   FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q)) :
  let D:=(x.d u.z u.hz.mem).D
  let r:=p.r u.z
  let ix:=excess v u.z
  ∃ l k:ℚ,Endpoint D r v.t U ix l k/\
   PaymentRows ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree v.t.natDegree U.natDegree ix
    (back49 D r v.t U+(U.natDegree+9*v.t.natDegree):ℕ) (ucL D v.t) l k (ukG v.t):=by
  obtain ⟨T,sub,sz,H,A,R,G,ρ,graph,real⟩:=u.select77 x hq ch all big pa fib hu ur hc room
  let d:=x.d u.z u.hz.mem
  have ct:=x.chart u.z u.hz.mem
  obtain ⟨ha,hb⟩:=u.VrY x ch
  obtain ⟨book⟩:=graph.ledger ct (x.kcap u.z u.hz.mem)
   (udI.uAhO ct (by omega) ha hb) (zeros77 g)
   (by intro i hi;rw [d.orders];exact (Finset.mem_filter.mp hi).2)
  obtain ⟨M,ground⟩:=udI.ground (D:=d.D) (U:=H) (P:=A) (S:=R)
   (r:=p.r u.z) (t:=v.t) (u:=U) (g:=G)
  exact u.paymentRows77 x hq ch all big graph book ground sub sz real no denied
theorem purchase77At (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all : ∀ a ∈ W,u.Admit B g a) (big:5000000000000000 ≤ W.card)
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (book:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros77 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 {T:Finset K} (sub:T ⊆ W) (low:W.card<=T.card+3007177325)
 (real : ∀ a ∈ T,ρ a ∈ H/\u.umI A R a (ρ a))
 (thr:ℚ)
 (hi : ∀ a ∈ W,thr ≤ 8100000*(udl.mass g Az a:ℚ)-12000000*((udl.gap u a).natDegree:ℚ)) :
 let D:=(x.d u.z u.hz.mem).D
 let r:=p.r u.z
 let ix:=excess v u.z
 ∀ {l₀ k₀ : ℚ},EndpointAt D r v.t U ix thr l₀ k₀->
 ∀ {plan:Plan},plan.Valid->∀ {credit den amount:ℚ},0 < den->
  plan.amount (book.funds M) D.n0 D.n1 D.n3 (ucL D v.t) r.natDegree v.t.natDegree ix / plan.den
   <=amount / den->
  credit<=Ledger77.face ((D.W_F:ℚ)-5242874) D.n3 r.natDegree v.t.natDegree U.natDegree ix
   (ucL D v.t) l₀ k₀ G.natDegree book.l-plan.cut*(1476740-l₀-ucL D v.t)->
  Ledger77.Purchase D.n0 D.n1 (ucL D v.t) l₀ k₀ credit den amount plan.cl plan.m plan.head plan.budget->
  ∃ E ⊆ W,W.card ≤ E.card+5000000000000000/\
   FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 intro D r ix l₀ k₀ ep plan valid credit den amount hd height net ticket
 have pay:Offer plan D r v.t U G ix book.l (book.funds M) l₀ k₀:=by
  intro w bound
  rw [mul_comm] at bound
  have low:=((le_div_iff₀ valid.div).mpr bound).trans height
  obtain ⟨win,cost⟩:=ticket w (by rw [mul_comm];exact (le_div_iff₀ hd).mp low)
  exact ⟨by linear_combination win+2*net,cost⟩
 let d:=x.d u.z u.hz.mem
 have ct:=x.chart u.z u.hz.mem
 have tp:=u.qS5 x hq ch
 have sz:6<=W.card:=by omega
 have ha0:=(u.VrY x ch).1
 have bound:=avoidBound ground book ct (by clear * - ha0;omega)
 obtain ⟨F,hF,free⟩:=u.exceptional77 x hq ch
 obtain ⟨J,hJ,clear⟩:=poles77 p hq (book.uks M)
 let V:=T \ (F ∪ J)
 obtain ⟨inc,card,large⟩:=retain big sub low hF (hJ.trans bound)
 have st:V ⊆ T:=Finset.sdiff_subset
 have rep:=fun a (h:a ∈ V) => real a (st h)
 refine ⟨V,inc,card,u.pay77 x hq ch all sz graph book ground rep inc ?_ ?_ valid large ?_⟩
 ·intro y hy
  exact clear y (fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ h))
 ·intro y hy
  exact free y (fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ h))
 intro y hy
 obtain ⟨mem,real'⟩:=rep _ hy
 obtain ⟨deg,hits,lm⟩:=u.facts77 x hq ch all sz graph (inc hy) mem real'
 obtain ⟨large,slope⟩:=ep.2.2.2.2.2 _ _ lm (Nat.le.intro deg) (hi y (inc hy))
 exact Plan.move valid (nativeLine ground book graph ct tp (zeroCount77 d) mem _ _ deg hits)
  large slope pay
/-- At the point where uDK3 has selected the pole book, choose one work
    endpoint. A net purchase there covers the whole retained family. -/
theorem payer77At (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all : ∀ a ∈ W,u.Admit B g a) (big:5000000000000000 ≤ W.card)
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (book:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros77 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 {T:Finset K} (sub:T ⊆ W) (low:W.card<=T.card+3007177325)
 (real : ∀ a ∈ T,ρ a ∈ H/\u.umI A R a (ρ a))
 (thr:ℚ)
 (hi : ∀ a ∈ W,thr ≤ 8100000*(udl.mass g Az a:ℚ)-12000000*((udl.gap u a).natDegree:ℚ)) :
 let D:=(x.d u.z u.hz.mem).D
 let r:=p.r u.z
 let ix:=excess v u.z
 ∃ l k:ℚ,EndpointAt D r v.t U ix thr l k/\Account D r v.t U G ix book.l (book.funds M) l k/\
  ∀ plan:Plan,plan.Valid->Offer plan D r v.t U G ix book.l (book.funds M) l k->
   ∃ E ⊆ W,W.card ≤ E.card+5000000000000000/\
    FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 let d:=x.d u.z u.hz.mem
 have ct:=x.chart u.z u.hz.mem
 have tp:=u.qS5 x hq ch
 have sz:6<=W.card:=by omega
 obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0<T.card by omega)
 obtain ⟨mem,ex⟩:=real _ ha
 obtain ⟨sd,ok,le⟩:=u.facts77 x hq ch all sz graph (sub ha) mem ex
 obtain ⟨l₀,k₀,ep⟩:=endpointAt (r:=p.r u.z) (t:=v.t) (u:=U)
  (ix:=excess v u.z) thr le (hi a (sub ha))
 have start:=(nativeLine ground book graph ct tp (zeroCount77 d) mem _ _ sd ok).faceLine
  ep.1 ep.2.2.1
 refine ⟨l₀,k₀,ep,start,?_⟩
 intro plan valid pay
 exact u.purchase77At x hq ch all big graph book ground sub low real thr hi ep valid valid.div
  (le_refl _) (le_refl _) pay
/-- In the absence of a family payment all 31 scalar inequalities hold
    together at the selected upper endpoint. -/
theorem paymentRows77At (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all : ∀ a ∈ W,u.Admit B g a) (big:5000000000000000 ≤ W.card)
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (book:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros77 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 {T:Finset K} (sub:T ⊆ W) (low:W.card<=T.card+3007177325)
 (real : ∀ a ∈ T,ρ a ∈ H/\u.umI A R a (ρ a))
 (thr:ℚ)
 (hi : ∀ a ∈ W,thr ≤ 8100000*(udl.mass g Az a:ℚ)-12000000*((udl.gap u a).natDegree:ℚ))
 (denied : ¬∃ E ⊆ W,W.card ≤ E.card+5000000000000000/\
  FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q)) :
 let D:=(x.d u.z u.hz.mem).D
 let r:=p.r u.z
 let ix:=excess v u.z
 ∃ l k:ℚ,EndpointAt D r v.t U ix thr l k/\
  PaymentRows ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree v.t.natDegree U.natDegree ix
   (back49 D r v.t U+(U.natDegree+9*v.t.natDegree):ℕ) (ucL D v.t) l k (ukG v.t):=by
 obtain ⟨l,k,ep,a,done⟩:=u.payer77At x hq ch all big graph book ground sub low real thr hi
 exact ⟨l,k,ep,closePaymentRows a (fun plan valid offer => denied (done plan valid offer))⟩
/-- Apply the 45 lower-endpoint inequalities before forgetting the
    mass in the existential argument of uDK2. -/
theorem billRows77At (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (pa:udK.ueG S 84 f.a) (all : ∀ a ∈ W,u.Admit B g a) (inj:Set.InjOn u.wes W)
 (hu:j.h u.z=U*V) (ur:U ∣ p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
 (room:v.t.natDegree+excess v u.z<=10000)
 (diag:let D:=(x.d u.z u.hz.mem).D
  uz2 (N47.H D) D.n0 D.n1 D.n3 (span D (p.r u.z) v.t (excess v u.z)))
 (tight:let D:=(x.d u.z u.hz.mem).D
  D.n0+D.n1+D.n3<=24100)
 (thr:ℚ) (many:Count77.limit+1+4*v.t.natDegree < W.card)
 (lo : ∀ a ∈ W,8100000*(udl.mass g Az a:ℚ)-12000000*((udl.gap u a).natDegree:ℚ) ≤ thr) :
 LevelRowsAt (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z) thr:=by
 let d:=x.d u.z u.hz.mem
 have ct:=x.chart u.z u.hz.mem
 have tp:=u.qS5 x hq ch
 have sz:6<=W.card:=by unfold Count77.limit at many;omega
 have lm (y:K):udl.mass g Az y<=d.D.n0:=by
  rw [<- zeroCount77 d]
  exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have data:=u.zVQ x hq ch all sz inj hu ur hc (loss:=2241+d.D.n0+ucL d.D v.t) (by
  intro y hy
  have hits:=u.zU9 x hq ch all sz y hy
  rw [udl.xi5 (P:=P) (Az:=Az) (x.d y (all y hy).good.mem)] at hits
  have ht:(u.lost x y).card<=udl.mass g Az y+ucL d.D v.t:=hits
  have:=lm y
  omega)
 obtain ⟨ha,hb⟩:=u.VrY x ch
 obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
 have ready:=udI.uAhO ct (show excess v u.z<=10000 by omega) ha hb
 obtain ⟨o,w⟩:=fromBillsAt (thr:=thr) (C:=zeros77 g) (l:=udl.mass g Az) ct tp (x.kcap u.z u.hz.mem)
  (by intro i hi;rw [d.orders];exact (Finset.mem_filter.mp hi).2) (zeroCount77 d)
  ready data (fun n => uhr.uAmf σ n (u.zCz x hq ch.rt) tp ct (u.uw8 x hq ch.rt pa tp))
  (fun _ _ _ _ ne => u.qBo hq ch ne) many (fun y hy => sub_le_iff_le_add.mp (lo y hy))
  (fun y hy => ⟨u.uxw x hq ch all sz y hy,lm y⟩)
 exact readoutRowsAt thr o w (x.area u.z u.hz.mem) diag (by dsimp only at tight;exact_mod_cast tight)
theorem nativeRows77At (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (big:5000000000000000<=W.card)
 (pa:udK.ueG S 84 f.a) (fib : ∀ {J:Finset K} {N:ℕ},
  (∀ y ∈ J,u.Admit B g y)->(J.image u.wes).card ≤ N->J.card ≤ N*105441+5)
 (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
 (room:v.t.natDegree+excess v u.z<=10000)
  (thr:ℚ)
  (hi : ∀ a ∈ W,thr ≤ 8100000*(udl.mass g Az a:ℚ)-12000000*((udl.gap u a).natDegree:ℚ))
  (denied : ¬∃ E ⊆ W,W.card ≤ E.card+5000000000000000/\
   FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q)) :
  let D:=(x.d u.z u.hz.mem).D
  let r:=p.r u.z
  let ix:=excess v u.z
  ∃ l k:ℚ,EndpointAt D r v.t U ix thr l k/\
   PaymentRows ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree v.t.natDegree U.natDegree ix
    (back49 D r v.t U+(U.natDegree+9*v.t.natDegree):ℕ) (ucL D v.t) l k (ukG v.t):=by
  obtain ⟨T,sub,sz,H,A,R,G,ρ,graph,real⟩:=u.select77 x hq ch all big pa fib hu ur hc room
  let d:=x.d u.z u.hz.mem
  have ct:=x.chart u.z u.hz.mem
  obtain ⟨ha,hb⟩:=u.VrY x ch
  obtain ⟨book⟩:=graph.ledger ct (x.kcap u.z u.hz.mem)
   (udI.uAhO ct (by omega) ha hb) (zeros77 g)
   (by intro i hi;rw [d.orders];exact (Finset.mem_filter.mp hi).2)
  obtain ⟨M,ground⟩:=udI.ground (D:=d.D) (U:=H) (P:=A) (S:=R)
   (r:=p.r u.z) (t:=v.t) (u:=U) (g:=G)
  exact u.paymentRows77At x hq ch all big graph book ground sub sz real thr hi denied
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end PoleLines77
end
