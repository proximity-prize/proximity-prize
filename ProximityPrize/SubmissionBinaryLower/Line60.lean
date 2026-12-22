import ProximityPrize.SubmissionBinaryLower.FieldGate60
import ProximityPrize.SubmissionBinaryLower.PlainClose60
import ProximityPrize.SubmissionBinaryLower.Price60



set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Affine60
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
private theorem one_row (W T w i:ℕ) (h:i≤T):
 W*T+w*i*i≤ (W-w*i)*(T-i)+i*(W+w*T):=by
 have a:=Nat.mul_le_mul_right (T-i) (show W≤ W-w*i+w*i by omega)
 have f (u:ℕ):u*(T-i)+u*i=u*T:=by rw[←mul_add,Nat.sub_add_cancel h]
 nlinarith only[a,f W,f (w*i)]
theorem area (W T w d:ℕ) (h:d≤T):
 (d+1)*(6*W*T+w*d*(2*d+1))≤
  6*(∑i∈Finset.range (d+1),(W-w*i)*(T-i))+3*d*(d+1)*(W+w*T):=by
 induction d with
 | zero=>simp;exact le_of_eq (by ring)
 | succ d ih=>
  rw[Finset.sum_range_succ]
  have a:=ih (Nat.le_of_succ_le h)
  have b:=one_row W T w (d+1) h
  nlinarith only[a,b]
theorem columns (b:Box):
 (b.d+1)*(6*(b.W+1)*(b.T+1)+b.w*b.d*(2*b.d+1))≤
  6*Fintype.card (Col b)+3*b.d*(b.d+1)*((b.W+1)+b.w*(b.T+1)):=by
 simp only[Col,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i=>(b.W+1-b.w*i)*(b.T+1-i))]
 exact area _ _ _ _ (b.h.trans (Nat.le_succ _))
end
section
def scale (a:ℕ):ℕ:=(a+4)/5
theorem scale_lb (a:ℕ):a≤5*scale a:=by unfold scale;omega
theorem scale_bill (a:ℕ) (h:9000≤a):
 2500000*(scale a*(scale a+1))≤100145*a^2:=by
 have e:5*scale a≤a+4:=by unfold scale;omega
 have z:=Nat.mul_le_mul e (Nat.add_le_add_right e 5)
 nlinarith only[z,Nat.mul_le_mul_right a h,h]
def level (F n j r:ℕ):ℕ:=
 10486850000+(F+2809000000*n+10000000000*j+1156000000*r)/1000000
def crate (F n j r:ℕ):Box:=⟨1048575,level F n j r,20000,200000000,by decide⟩
structure Range (F n j r k reg:ℕ):Prop where
 n0:n≤9000
 joint:j≤9000
 motion:r≤k
 extra:k≤9000
 many:reg≤2097152
 ex:F≤4970250000*reg+230000000000000
 defic:level F n j r+14100*2097152≤14100*(1478101+reg)+380000000
theorem ceiling {F n j r k reg:ℕ} (h:Range F n j r k reg):level F n j r≤21500000000:=by
 have:=h.defic
 have:=h.many
 omega
theorem fieldEnough {F n j r k reg A:ℕ} (h:Range F n j r k reg)
 (a:2500000*A+685436250000*reg≤100145*F+2500000*(10600*10601*n+20000*20001*j)):
 A*(200000000+1)+6800*6801*(level F n j r+200000000*r+20000*k+1)<
 2*Fintype.card (Col (crate F n j r)):=by
 have c:=columns (crate F n j r)
 simp only[crate] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h5,h6,h7⟩
 unfold level at *
 omega
end
end
end ProximityPrize.SubmissionBinaryLower.Affine60
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6407NativeLabelAssembly B6407NativePlace B6407NativePlace.Fourth47
open B6401QuotInterp B6402HardFactor B6407GradedShear
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
variable {D:KerD45Data}
set_option maxHeartbeats 4800000
open Family47
def Paid60 (D:KerD45Data):Prop :=
 338184028000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      4000000000000+20000000*(back49 D 1 1 1:ℤ)
def UnitPriceG60:Prop :=
 ∀{D:KerD45Data} {s:KerD45Syzygy D},GTame47 s → Paid60 D
theorem Area.price54 (ar:Area D) (ps:Paid60 D) (l c:ℕ) (sm:c≤D.n0) {a:ℤ} {B:ℕ}
  (ticket:Ticket54 a B) (buy:Credit54 a l c):
  ∃s:ℤ,Graph47.Ledger.quote51 D (2*(l+1040)) s (B-7251) ∧
   Graph47.Ledger.rate D 1 1 1 0 (l+1040) s c:=by
 obtain ⟨ll,_,cc,ia⟩:=buy
 have ht:=ar.ok.2
 have hx:HeightSlack47 D 0=0:=by unfold HeightSlack47;omega
 have exc:=ar.exc
 obtain ⟨s,d,m,e,x,y,p,u1,u2,u3,u4,u5,ka,lv⟩:=
  ticket.2 ((D.n0:ℤ)+D.n1+D.n3) (by positivity) (by omega) (by omega)
 unfold Graph47.Ledger.quote51 Graph47.Ledger.bad Graph47.Ledger.rate
 simp only[hx,natDegree_one]
 refine ⟨s,⟨d,m,e,x,y,p,u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear * - u3;omega
 ·clear * - u4 u2 ll sm ht;omega
 ·clear * - u5;omega
 unfold Paid60 at ps
 clear * - ps ka sm ia
 omega
theorem layered51 (gprice:UnitPriceG60) {D:KerD45Data} (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (rt:Route47 D)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479141≤((fitsProjective47 D (P y) 1 1)\C).card+(l+1040))
  (sm:C.card≤D.n0) (B:ℕ) (ok:Coupon54 l C.card B):
  U.card≤B:=by
 obtain ⟨a,tk,buy⟩:=ok
 have minB:=tk.1
 by_cases many:59000000000≤U.card
 case neg=>omega
 obtain ⟨s,side⟩:=rt
 have pair:Area D∧Paid60 D:=by
  rcases side with t|t
  ·exact ⟨Area.g47 t.1 t.2,gprice t⟩
  refine ⟨Area.ab47 t,?_⟩
  have h:=buy.2.1
  have p:=Plain60.priceAB60 (ℓ:=l) ct cap t inj deg graph C loC (by omega) sm (by omega) fits many
  unfold Paid60
  clear * - p
  omega
 obtain ⟨s',q,b⟩:=pair.1.price54 pair.2 l C.card sm tk buy
 refine le_trans (layer51 ct cap U P inj deg graph _ C loC fits _ _ q b) ?_
 omega
theorem scalar51 (gprice:UnitPriceG60):ScalarLaw51:=by
 intro u g U P Az low same many live
 have cap:g.WF≤5637500:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain ⟨d,s,_,t⟩:=live j hj
  have ar:Area d.D:=by
   rcases t with t|t
   ·exact Area.g47 t.1 t.2
   exact Area.ab47 t
  have ht:=ar.cap
  unfold N47.H at ht
  rw[d.weight] at ht
  omega
 obtain ⟨A,b,c⟩:=N47.clean47 g low cap
 obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain ⟨d,s,ds,side⟩:=live z hz
 have ct:=N47.chart47 d (c z cz)
 have each (y:K) (hy:y∈U):
   (P y).natDegree≤1048575 ∧
   (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative∧d.D.f1.eval (P y)≠0) ∧
   1479141≤((fitsProjective47 d.D (P y) 1 1)\(∅:Finset I)).card+1040:=by
  obtain ⟨e,_,_⟩:=live y hy
  rw[←e.message]
  have hh:d.D.F=e.D.F:=d.contact.trans ((same z y).trans e.contact.symm)
  refine ⟨e.D.hPdeg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold KerD45Data.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold KerD45Data.f1
    rw[hh]
   rw[h0,h1]
   refine ⟨?_,e.D.f1_eval_P_ne_zero⟩
   have h:=Projective47.at_real47 e.D
   rw[mul_comm]
   exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆fitsProjective47 d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1478101≤e.D.Az.card:=e.D.hAz_card
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have bnd:=layered51 gprice ct ds ⟨s,side⟩ V P inj (fun y h=>(each y (sub h)).1)
  (fun y h=>(each y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(each y (sub h)).2.2)
  (by simp) _ ⟨_,ticket54_0,by simp[Credit54]⟩
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
end
section
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 3800000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
section
open AlphaTerminalLog6430
def Account60 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop :=
 Price60 ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (rebate49 D r (t^2*u))
def Terms60 (t n m v db dt du ix back j l g:ℤ):Prop:=
   339284028000-1100000*t-20000*back-1061250*n-1420000*m+1329750*v-844000*db-320000*dt+1120000*du-1600000*ix-4480250*j-2500000*l+1200000*g<0 ∧
   -520721972000+900000*t-20000*back+13038750*n+12680000*m+17329750*v-844000*db-1720000*dt-880000*du+2000000*ix+7419750*j≤0 ∧
   -439717600000+900000*t-20000*back+1100000*n+3550250*m+8200000*v-2000000*db-1720000*dt-880000*du+2000000*ix-2580250*j≤0
variable {r t u:K[X]} {i:ℕ}
theorem Account60.bounds (ac:Account60 D r t u i):
  3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)≤22120∧D.n0≤9000:=by
 exact ⟨by exact_mod_cast ac.span,by exact_mod_cast ac.few⟩
theorem Account60.paid (ac:Account60 D 1 1 1 0):Paid60 D:=by
 have p:=ac.unit (by simp) (by simp) (by simp) rfl
 unfold Paid60
 apply (Int.cast_le (R:=ℚ)).mp
 simp only[back49,natDegree_one,mul_zero,add_zero,Nat.sub_zero]
 push_cast
 linarith only[p]
theorem Account60.work (ac:Account60 D r t u i) (tn:t≠0)
 (l g:ℕ) (lm:l≤D.n0) (gm:g≤r.natDegree)
 (no:¬Graph47.Ledger.shade49 D r t u i (1040+l+Tloss47 D t) g 510):
 Terms60 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (rebate49 D r (t^2*u)) (Tloss47 D t) l g:=by
 have p:=Price60.work ac (Tloss47 D t) l g (by positivity)
   (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
   (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
 unfold Graph47.Ledger.shade49 back49 at no
 have x: -333084028000+1100000*((D.W_F:ℤ)-5242874)+20000*(rebate49 D r (t^2*u):ℤ)+
    3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
    1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
  clear * - no
  omega
 have h:=Int.cast_le (R:=ℚ) |>.mpr x
 push_cast at h
 obtain ⟨p1,p2,p3⟩:=p h
 unfold Terms60
 refine ⟨?_,?_,?_⟩
 ·apply (Int.cast_lt (R:=ℚ)).mp
  push_cast
  exact p1
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  exact p2
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast
 exact p3
end
section
open Affine60
section
theorem directBound60 {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:Terms60 ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:3*(db+dt+ix)+2*(n+dt)≤22120) (few:n≤9000)
 (jt:j≤dt) (sl:h≤4*ix) (gg:q≤dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+40500*1478101+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db≤g+a):
 Range F n j db (db+dt+ix) reg ∧
 5*level F n j db<E+5*(10600*l+20000*j+6800*g):=by
 obtain ⟨p1,p2,p3⟩:=ps
 unfold level
 refine ⟨⟨few,by omega,by omega,by omega,by omega,?_,?_⟩,?_⟩
 ·clear * - p3 money wf shape
  omega
 ·clear * - p2 money wf shape
  unfold level
  omega
 clear * - p1 money earned wf sl gg degree
 omega
end
noncomputable section
namespace Slot47
variable (a:Slot47)
def past (k:List L):=a.d.keys.filter fun j=>j.length<k.length ∧
 ∀P:L[X],keyMatches k P→keyMatches j P
def mass60 (k:List L):=scale (a.d.wt k)
def pack60 (y:K):=a.d.keys.filter (a.scored y)
def value60 (y:K):=∑j∈a.pack60 y,a.mass60 j
def size60 :=∑j∈a.d.keys,a.mass60 j*(a.mass60 j+1)
theorem past_eq {y:K} {k:List L} (h:a.scored y k):
 (a.pack60 y).filter (fun j=>j.length<k.length)=a.past k:=by
 ext i
 simp only[pack60,past,Finset.mem_filter]
 constructor
 ·rintro ⟨⟨hi,_,p⟩,l⟩
  refine ⟨hi,l,?_⟩
  intro s hh j
  let u:Fin k.length:=⟨j.val,j.isLt.trans l⟩
  exact (hh u).trans ((h.2 u).symm.trans (p j))
 rintro ⟨hi,l,hk⟩
 exact ⟨⟨hi,h.1,hk _ h.2⟩,l⟩
theorem past_cnt {i j:K} {k:List L} (hk:k∈a.d.keys) (h:a.scored i k) (g:a.scored j k):
 (a.past k).card+1≤a.cnt i j:=by
 rw[←Finset.card_insert_of_notMem (a:=k) (by simp[past])]
 apply Finset.card_le_card
 apply Finset.insert_subset (Finset.mem_filter.mpr ⟨hk,h,g⟩)
 intro w hw
 obtain ⟨m,_,e⟩:=Finset.mem_filter.mp hw
 exact Finset.mem_filter.mpr ⟨m,⟨h.1,e _ h.2⟩,g.1,e _ g.2⟩
theorem past_single (x:L):a.past [x]=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro k h
 obtain ⟨m,e,_⟩:=Finset.mem_filter.mp h
 have:=List.length_pos_iff.mpr (a.d.pos k m)
 change k.length<1 at e
 omega
theorem value_le (y:K):a.credit y≤5*a.value60 y:=by
 rw[points,value60,pack60,←Finset.sum_filter,Finset.mul_sum]
 exact Finset.sum_le_sum fun _ _=>scale_lb _
theorem zero_value {y:K} (h:a.cnt y y≤0):a.value60 y=0:=by
 have g:a.pack60 y=∅:=by
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
  have:=a.past_cnt m s s
  omega
 simp only[value60,g,Finset.sum_empty]
theorem size_le:a.size60*2500000≤100145*a.d.cost:=by
 unfold size60 Deck.cost
 rw[Finset.sum_mul,Finset.mul_sum]
 exact Finset.sum_le_sum fun j hj=>by rw[mul_comm];exact scale_bill _ (a.d.unit j hj)
theorem size_save {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500):
 a.size60*2500000+685436250000≤100145*a.d.cost:=by
 unfold size60 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>scale_bill _ (a.d.unit i (Finset.mem_of_mem_erase hi)))
 rw[←Finset.mul_sum,←Finset.mul_sum] at h
 unfold mass60
 rw[hw]
 norm_num[scale] at h ⊢
 omega
def center60 (v:Option L) (f g:List L→ L[X]) (k:List L):Center L:=
 ⟨v,f k,g k,(a.past k).card,∑j∈a.past k,a.mass60 j,a.mass60 k⟩
theorem through {b:Box} (v:Option L) (f g:List L→ L[X]) (c:Col b→ L)
 (i:K) (z:L) (P:L[X])
 (ok:∀k∈a.d.keys,Rows (fiber c v z) ((a.center60 v f g k).atZ z)
    (a.past k).card (∑j∈a.past k,a.mass60 j) (a.mass60 k))
 (hit:∀k∈a.d.keys,a.scored i k→(X:L[X])^((a.past k).card+1)∣P-(f k+C z*g k)):
 (X:L[X])^(a.value60 i)∣(fiber c v z).eval P:=by
 apply Order.eval (h:=(a.pack60 i).card)
 apply Affine60.path a.mass60 List.length (fun k=>f k+C z*g k) P (fiber c v z) (a.pack60 i)
 ·intro k hk j hj he
  have x:=(Finset.mem_filter.mp hk).2.2
  have y:=(Finset.mem_filter.mp hj).2.2
  refine List.ext_get he ?_
  intro l h g
  exact (x ⟨l,h⟩).symm.trans (y ⟨l,g⟩)
 intro k hk
 obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
 dsimp only
 rw[a.past_eq s]
 exact ⟨ok _ m,hit _ m s⟩
end Slot47
namespace Graph47.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
def J60 (D:KerD45Data) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=> D.k i=1∧t.eval (BinaryIRSProfile.domain i)=0
abbrev Rows60 (M:Finset L):Type:=
 (Σ v:places M,(b.d v.val).d.keys) ⊕ (Z₀ ⊕ J60 D t)
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def marks60 (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.d z.1.val).center60 z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10600)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem bill60 (M:Finset L):
 Affine60.bill (b.marks60 f h u₀ u₁ M)=
   (∑v∈places M,(b.d v).size60)+10600*10601*Z₀.card+20000*20001*Tloss47 D t:=by
 rw[Affine60.bill,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 simp only[marks60,Sum.elim_inl,Sum.elim_inr,Slot47.center60,Mark,Finset.sum_const,
   Finset.card_univ,Fintype.card_coe,smul_eq_mul]
 rw[←add_assoc,mul_comm Z₀.card,mul_comm (J60 D t).card]
 congr 2
 rw[←Finset.sum_coe_sort (places M) (fun v=>(b.d v).size60)]
 apply Finset.sum_congr rfl
 intro i _
 exact Finset.sum_coe_sort _ (fun k=>
  (b.d i.val).mass60 k*((b.d i.val).mass60 k+1))
include w
theorem save60:
 2500000*(∑v∈places M,(b.d v).size60)+685436250000*(regular D).card≤
   100145*b.funds M:=by
 let R:=(regular D).image (fun i=>some (x i))
 have sub:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have eq:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
 have val:685436250000*(regular D).card=∑v∈places M,if v∈R then 685436250000 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,eq,smul_eq_mul,mul_comm]
 rw[funds,val,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 rw[mul_comm 2500000]
 split_ifs with hR
 ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d _).size_save mi mw
 rw[Nat.add_zero]
 exact (b.d _).size_le
theorem price60 (zn:Z₀.card=D.n0)
 (a:Range (b.funds M) D.n0 (Tloss47 D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card):
 let B:=crate (b.funds M) D.n0 (Tloss47 D t) r.natDegree
 Affine60.bill (b.marks60 f h u₀ u₁ M)*(B.T+1)+6800*6801*(B.W+200000000*r.natDegree+20000*(r.natDegree+t.natDegree+ix)+1)<
 2*Fintype.card (Col B):=by
 apply fieldEnough a
 rw[b.bill60,zn]
 have:=b.save60 w
 omega
theorem insured60
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.marks60 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 14100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marks60,Sum.elim_inl,Slot47.center60,Slot47.mass60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
end
section
def bonus60 (T:Finset I) (n:ℕ) (v:L):ℕ:=if v∈T.image x then n else 0
def tally60 (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.d none).value60 i
 | some v=>(b.d (some v)).value60 i+bonus60 T 10600 v+bonus60 (J60 D t) 20000 v
def active60 (M:Finset L):= (M.filter (fun v=>(b.d (some v)).d.keys.Nonempty))∪Finset.univ.image x
theorem live60 (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.tally60 T i (some v)):
 v∈b.active60 M:=by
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
 simp[tally60,Slot47.value60,Slot47.pack60,d,bonus60,no] at h
theorem active_size60 (M:Finset L)
 (h:Range (b.funds M) D.n0 (Tloss47 D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card):
 (b.active60 M).card≤200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:81000000*A.card≤b.funds M:=by
  unfold funds
  rw[split_inf]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,←smul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=(b.d (some v)).d.unit e he
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=h.ex
 have z:=h.many
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
theorem overlay60 {T:Finset I} (cost:ℕ) (grid:Finset.univ.image x⊆M):
 (∑v∈M,bonus60 T cost v)=cost*T.card:=by
 have sub:T.image x⊆M:=(Finset.image_mono x (Finset.subset_univ T)).trans grid
 unfold bonus60
 rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,
  Finset.card_image_of_injective _ x_inj,smul_eq_mul,mul_comm]
include w in
theorem credit60 (T:Finset I) (i:K):
 b.reward M i+5*(10600*T.card+20000*Tloss47 D t)≤
  5*(b.tally60 T i none+∑v∈M,b.tally60 T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.d v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.d v).value60 i)] at z
 change b.reward M i≤_ at z
 simp only[tally60,Finset.sum_add_distrib,overlay60 _ w.grid]
 change _≤5*((b.d none).value60 i+
   ((∑v∈M,(b.d (some v)).value60 i)+10600*T.card+20000*Tloss47 D t))
 omega
def localP60 (A:L[X]):Option L→ L[X]
 | none=>reflect 1048575 A
 | some v=>taylor v A
theorem mark_dvd60 {B:Box} {c:Col B→ L} {u₀ u₁:I→ K} {z:L} {A:L[X]} {i:I} {m:ℕ}
 (hit:A.eval (x i)=ι (u₀ i)+z*ι (u₁ i))
 (a:Rows (fiber c (some (x i)) z) ((Mark (x i) (ι (u₀ i)) (ι (u₁ i)) m).atZ z) 0 0 m):
 (X:L[X])^m∣(fiber c (some (x i)) z).eval (taylor (x i) A):=by
 have n:Order (fiber c (some (x i)) z) (taylor (x i) A) 0 0:=fun j=>by simp
 rw[←Nat.zero_add m]
 apply (n.step a ?_).eval
 rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,taylor_eval,zero_add,hit]
 simp[Center.atZ,Mark]
end
section
def triple60 {F:Type} [Field F] (z:K→F) (P:K→ F[X]) (a b c:K):F[X]:=
 C (z b-z a)*P c-C (z c-z a)*P b+C (z c-z b)*P a
theorem triple_local60 (z:K→ K) (P:K→ K[X]) (a b c:K) (v:Option L):
 localP60 ((triple60 z P a b c).map ι) v=
 triple60 (fun i=>ι (z i)) (fun i=>localP60 ((P i).map ι) v) a b c:=by
 cases v<;>simp only[triple60,localP60,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
  map_C,map_sub,map_add,taylor_mul,taylor_C,reflect_add,reflect_sub]
 simp only[←map_sub C,reflect_C_mul]
theorem triple_fit60 (z:K→ L) (P:K→ L[X]) (Q:K→Prop) (n:ℕ) (inj:Function.Injective z)
 (ok:∀a b c,Q a→Q b→Q c→a≠b→(X:L[X])^n∣triple60 z P a b c):
 ∃f h:L[X],∀y,Q y→(X:L[X])^n∣P y-(f+C (z y)*h):=by
 by_cases e:∃a b,Q a∧Q b∧a≠b
 ·obtain ⟨a,b,ha,hb,ne⟩:=e
  let d:=z b-z a
  have dn:d≠0:=sub_ne_zero.mpr (fun h=>ne (inj h.symm))
  let h:=C d⁻¹*(P b-P a)
  refine ⟨P a-C (z a)*h,h,?_⟩
  intro c hc
  have eq:C d*(P c-(P a-C (z a)*h+C (z c)*h))=triple60 z P a b c:=by
   have he:C d*h=P b-P a:=by unfold h;rw[←mul_assoc,←map_mul,mul_inv_cancel₀ dn,map_one,one_mul]
   unfold triple60
   rw[map_sub,map_sub,map_sub]
   unfold d at he
   rw[map_sub] at he
   linear_combination (C (z a)-C (z c))*he
  have d0:=dvd_mul_of_dvd_right (ok a b c ha hb hc ne) (C d⁻¹)
  rw[←eq,←mul_assoc,←map_mul,inv_mul_cancel₀ dn,map_one,one_mul] at d0
  exact d0
 by_cases m:∃a,Q a
 ·obtain ⟨a,ha⟩:=m
  refine ⟨P a,0,?_⟩
  intro c hc
  have eq:c=a:=by by_contra ne;exact e ⟨c,a,hc,ha,ne⟩
  simp[eq]
 exact ⟨0,0,fun y hy=>False.elim (m ⟨y,hy⟩)⟩
theorem top60 (P:K[X]) (n:ℕ) (a:P≠0→P.natDegree+n≤1048575):
 (X:L[X])^n∣localP60 (P.map ι) none:=by
 by_cases e:P=0
 ·simp[localP60,e]
 have ht:=a e
 rw[localP60,X_pow_dvd_iff]
 intro j hj
 rw[coeff_reflect,revAt_le (by omega)]
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_map]
 omega
theorem finite60 (P:K[X]) (n:ℕ) (v:L) (a:P≠0→n≤ord v P):
 (X:L[X])^n∣localP60 (P.map ι) (some v):=by
 by_cases e:P=0
 ·simp[localP60,e]
 exact (taylor_power_dvd _ _ _).mpr ((pow_dvd_pow _ (a e)).trans (pow_rootMultiplicity_dvd _ _))
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev box60 (M:Finset L):=crate (b.funds M) D.n0 (Tloss47 D t) r.natDegree
def Across60 (M:Finset L) (i:K) (z:L) (A:L[X]):Prop:=
 ∀v∈places M,∀k∈(b.d v).d.keys,(b.d v).scored i k→
 (X:L[X])^(((b.d v).past k).card+1)∣localP60 A v-(f v k+C z*h v k)
structure Proof60 (M:Finset L) (i:K) (z:L) (A:L[X]) (T:Finset I):Prop where
 matchKey:b.Across60 f h M i z A
 sub:T⊆Z₀
 avoid:∀j∈T,D.k j=0∧(b.d (some (x j))).value60 i=0
 both:∀j∈T∪J60 D t,A.eval (x j)=ι (u₀ j)+z*ι (u₁ j)
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem overlay_dvd60
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 (check:Meets (b.marks60 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.tally60 T i v)∣(fiber c v z).eval (localP60 A v):=by
 have step:(X:L[X])^((b.d v).value60 i)∣(fiber c v z).eval (localP60 A v):=by
  refine (b.d v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[tally60,bonus60,bonus60]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=x_inj he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[(p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact mark_dvd60 (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.d (some (x m))).value60 i=0:=by
    rw[dry]
    exact Slot47.blank.zero_value (by rw[Slot47.self,if_neg (show ¬Slot47.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact mark_dvd60 (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem sweep60 (N:Motion L (b.box60 M)) (m:N.m=6800)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.box60 M)→ L}
 (check:Meets (b.marks60 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.active60 M,IsCoprime (X-C x) G)
 (many:5*(b.box60 M).W<b.reward M i+5*(10600*T.card+20000*Tloss47 D t+6800*G.natDegree)):
 sectionValue c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.tally60 T i)
  (fun x hx e=>ex x (b.live60 T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.overlay_dvd60 f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.overlay_dvd60 f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.credit60 w T i
 rw[m]
 omega
end
section
def Room60 (M:Finset L):Prop:=
 Range (b.funds M) D.n0 (Tloss47 D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card
include w in
theorem rebate60 (a:Graph47 D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:Account60 D r t u ix) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1478101≤good D P S t i Z₀+l+Tloss47 D t)
 (no:¬shade49 D r t u ix (1040+l+Tloss47 D t) k 510):
 b.Room60 M∧5*(b.box60 M).W<b.reward M i+5*(10600*l+20000*Tloss47 D t+6800*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine directBound60 (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2
  (Tloss47_t D a.tn) b.lc (natDegree_le_of_dvd a.gt a.tn) money ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 clear * - er ok
 omega
end
section
open B6407IntFarkas (CapWitness)
open B6407NativeLabelAssembly P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (linePow)
def cap60 (q:ℕ):CapWitness:=
 ⟨true,1771,(if q=1 then 14795700511 else 11096775383),(if q=1 then 93 else 124),(if q=1 then 74 else 78),(if q=1 then 429452 else 429448),18128679421,(if q=1 then 14862076159 else 22293321883),0,0⟩
theorem deficit60 {W:ℕ} {T:Finset I} {r:Finset I} (v:I→ℕ)
 (h:W+14100*2097152≤14100*(1478101+r.card)+380000000)
 (m:1478101≤T.card) (k:∀i∈r,14100≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(4588:ℤ)*((T.card:ℤ)-1478101)≤380000000:=by
 have a:=Finset.card_union_add_card_inter T r
 have c:=(Finset.card_le_univ (T∪r))
 rw[BinaryIRSProfile.card_index] at c
 have h1:=(Finset.sum_le_sum (s:=T∩r) (fun i hi=>k i (Finset.mem_inter.mp hi).2)).trans
   (Finset.sum_le_sum_of_subset (show T∩r⊆T from Finset.inter_subset_left))
 rw[Finset.sum_const,smul_eq_mul] at h1
 rw[←Nat.cast_sum]
 omega
theorem pay60 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (many:∀z∈E,1478101≤(Az z).card)
 (ok:b.Room60 M)
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤20000)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*200000000)
 (wt:weightedSupportDegree Q wY≤(b.box60 M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (m:∀i∈regular D,14100≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (3650000000000000000*q):=by
 have sz:weightedSupportDegree Q wY≤21500000000:=wt.trans (ceiling ok)
 have debt:=ok.defic
 have ticket:SliceTicket u₀ u₁ q E P Az (3649999999900000000*q):=
  SliceTicket.lineOrder Q 4588 20000 (q*200000000) 21500000000 380000000
   (cap60 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z hz=>deficit60 (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ((Nat.add_le_add_right wt _).trans debt) (many z hz) m)
 refine ⟨∅,1,fun _=>E,fun _=>3649999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
