import ProximityPrize.SubmissionBinaryLower.FieldGate60
import ProximityPrize.SubmissionBinaryLower.PlainClose60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false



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
theorem scale_bill (a:ℕ) (h:10000≤a∧5∣a):
 2500000*(scale a*(scale a+1))≤100050*a^2:=by
 obtain ⟨ha,k,rfl⟩:=h
 have hs:scale (5*k)=k:=by unfold scale;omega
 rw[hs]
 nlinarith only[ha]
def level (F n j r reg n3:ℕ):ℕ:=
 (10485659364*1000000000000+1000478*F+3108241040000000*n+
  10000123080000000*j+194667960000000*r-
  2196610000000*reg-4682640000000*n3)/1000000000000
def crate (F n j r reg n3:ℕ):Box:=⟨1048575,level F n j r reg n3,20000,364799000,by decide⟩
structure Range (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10666
 many:reg+n3≤2097152
 joint1:j≤n1
 ex:F≤4970250000*reg+240000000000000
 defic:level F n j r reg n3+2950*n+10050*(n1-j)≤14100*1477540+299000000
theorem ceiling {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):level F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem level_bounds (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=level F n j r reg n3
 1000000000000*L+2196610000000*reg+4682640000000*n3 ≤
   10485659364*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r ∧
 10485659364*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r <
   1000000000000*(L+1)+2196610000000*reg+4682640000000*n3:=by
 dsimp only
 set S:=10485659364*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r
 have hs:2196610000000*reg+4682640000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-2196610000000*reg-4682640000000*n3+2196610000000*reg+4682640000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-2196610000000*reg-4682640000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-2196610000000*reg-4682640000000*n3) (b:=1000000000000) (by decide)
 unfold level
 constructor<;>linarith only[eq,hd1,hd2]
theorem fieldEnough {F n j r k reg n3 n1 A:ℕ} (h:Range F n j r k reg n3 n1)
 (a:2500000*(6*A)+
    (3*(364799000+1)*213262500000+2500000*14099*14100*14101)*reg+
    (3*(364799000+1)*450000000000+2500000*19999*20000*20001)*n3 ≤
    3*(364799000+1)*100050*F+
    2500000*((3*(364799000+1)*11150*11151-11149*11150*11151)*n+
             (3*(364799000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 2790 (level F n j r reg n3+364799000*r+20000*k) 1048575)<
 Fintype.card (Col (crate F n j r reg n3)):=by
 have c:=columns (crate F n j r reg n3)
 simp only[crate] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h8,h9⟩
 obtain ⟨_,hhi⟩:=level_bounds F n j r reg n3 h56
 have hcap:1048575*2790≤level F n j r reg n3+364799000*r+20000*k+1:=by linarith only[a,hhi,h56]
 have mw:=rows_sizeW_eq 2790 (level F n j r reg n3+364799000*r+20000*k) 1048575 hcap
 linarith only[c,mw,a,hhi,h4]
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
set_option maxHeartbeats 2000000
open Family47
def Paid60 (D:KerD45Data):Prop :=
 342728128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      (4300000000000+(if D.n0≤2000 then 0 else 300000000000))+20000000*(back49 D 1 1 1:ℤ)
def UnitPriceG60:Prop :=
 ∀{D:KerD45Data} {s:KerD45Syzygy D},GTame47 s → Paid60 D
def PaidSubset64 (D:KerD45Data) (c:ℕ):Prop :=
 342728128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      ((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ c≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*((D.n0:ℤ)-c)+20000000*(back49 D 1 1 1:ℤ)
theorem Area.price54 (ar:Area D) (l c:ℕ) (ps:Paid60 D ∨ PaidSubset64 D c) (sm:c≤D.n0) {a:ℤ} {B:ℕ}
  (ticket:Ticket54 a B) (buy:Credit54 a l c):
  ∃s:ℤ,Graph47.Ledger.quote51 D (2*(l+1521)) s (B-7251) ∧
   Graph47.Ledger.rate D 1 1 1 0 (l+1521) s c:=by
 obtain ⟨ll,_,cc,ia⟩:=buy
 have ht:=ar.ok.2
 have hx:HeightSlack47 D 0=0:=by unfold HeightSlack47;omega
 have exc:=ar.exc
 obtain ⟨N,hN,s,d,m,e,x,y,p,u1,u2,u3,u4,u5,ka,lv⟩:=
  ticket.2 ((D.n0:ℤ)+D.n1+D.n3) (by positivity) (by omega) (by omega)
 unfold Graph47.Ledger.quote51 Graph47.Ledger.bad Graph47.Ledger.rate
 simp only[hx,natDegree_one]
 have bound:(targets D).card≤N:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=sumsR D
  omega
 refine ⟨s,⟨N,bound,d,m,e,x,y,p,u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear * - u3;omega
 ·clear * - u4 u2 ll sm ht;omega
 ·clear * - u5;omega
 rcases ps with ps|ps
 · unfold Paid60 at ps
   clear * - ps ka sm ia
   split_ifs at ps ka <;> omega
 unfold PaidSubset64 at ps
 clear * - ps ka sm ia cc
 split_ifs at ps ka <;> omega
theorem layered51 (gprice:UnitPriceG60) {D:KerD45Data} (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (rt:Route47 D)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C).card+(l+1521))
  (signal:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
  (sm:C.card≤D.n0) (B:ℕ) (ok:Coupon54 l C.card B):
  U.card≤B:=by
 obtain ⟨a,tk,buy⟩:=ok
 have minB:=tk.1
 by_cases many:59000000000≤U.card
 case neg=>omega
 obtain ⟨s,side⟩:=rt
 have pair:Area D∧(Paid60 D ∨ PaidSubset64 D C.card):=by
  rcases side with t|t
  ·exact ⟨Area.g47 t.1 t.2,Or.inl (gprice t)⟩
  refine ⟨Area.ab47 t,Or.inr ?_⟩
  have qq:=buy.1
  have h:=buy.2.1
  have p:=Plain60.priceAB60 (ℓ:=l) ct cap t inj deg graph C loC (by omega) h sm (by omega) (by omega) fits signal many
  unfold PaidSubset64
  clear * - p
  split_ifs at * <;> omega
 obtain ⟨s',q,b⟩:=pair.1.price54 l C.card pair.2 sm tk buy
 refine le_trans (layer51 ct cap U P inj deg graph _ C loC fits _ _ q b) ?_
 omega
theorem scalar51 (gprice:UnitPriceG60):ScalarLaw51:=by
 intro u g U P Az low same many gap63 live
 have cap:g.WF≤5649000:=by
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
   1479061≤((fitsProjective47 d.D (P y) 1 1)\(∅:Finset I)).card+1521:=by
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
   have ha:1477540≤e.D.Az.card:=e.D.hAz_card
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
 have sig63:∀y∈V,FullSignal67 d.D (fitsProjective47 d.D (P y) 1 1):=by
  intro y hy
  obtain ⟨e,_,_⟩:=live y (sub hy)
  refine gapSignal63 d.D (Az y) _ ?_ ?_ ?_
  ·rw[←e.fitSet];exact e.D.hAz_card
  ·rw[d.weight,d.orders];exact gap63 y (sub hy)
  intro i hi _
  rw[←e.message]
  rw[←e.fitSet] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
    rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=layered51 gprice ct ds ⟨s,side⟩ V P inj (fun y h=>(each y (sub h)).1)
  (fun y h=>(each y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(each y (sub h)).2.2)
  sig63 (by simp) _ ⟨_,ticket54_0,by simp[Credit54]⟩
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
end
section
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
   1371651970649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∧
   -1730908029350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0 ∧
   -449717600000+900000*t-20000*back+1100000*n+3550250*m+8200000*v-2000000*db-1720000*dt-880000*du+2000000*ix-2580250*j≤0
variable {r t u:K[X]} {i:ℕ}
theorem Account60.bounds (ac:Account60 D r t u i):
  15*(r.natDegree+t.natDegree+i)+10*(D.n0+t.natDegree)+i≤160000∧D.n0≤15000:=by
 exact ⟨by exact_mod_cast ac.span,by exact_mod_cast ac.few⟩
theorem Account60.paid (ac:Account60 D 1 1 1 0):Paid60 D:=by
 have p:=ac.unit (by simp) (by simp) (by simp) rfl
 unfold Paid60
 split <;> apply (Int.cast_le (R:=ℚ)).mp
 all_goals
  simp only[back49,natDegree_one,mul_zero,add_zero,Nat.sub_zero]
  push_cast
  linarith only[p]
theorem Account60.work (ac:Account60 D r t u i) (tn:t≠0)
 (l g:ℕ) (lm:l≤D.n0) (gm:g≤r.natDegree)
 (no:¬Graph47.Ledger.shade49 D r t u i (1521+l+Tloss47 D t) g 510):
 Terms60 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (rebate49 D r (t^2*u)) (Tloss47 D t) l g:=by
 have p:=Price60.work ac (Tloss47 D t) l g (by positivity)
   (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
   (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
 unfold Graph47.Ledger.shade49 back49 at no
 have x: -337628128000+1100000*((D.W_F:ℤ)-5242874)+20000*(rebate49 D r (t^2*u):ℤ)+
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
 (sm:15*(db+dt+ix)+10*(n+dt)+ix≤160000) (few:n≤15000)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:q≤dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+40500*1477540+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db≤g+a):
 Range F n j db (db+dt+ix) reg v m ∧
 5*level F n j db reg v<E+5*(11150*l+20000*j+2790*g):=by
 obtain ⟨p1,p2,p3⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=level_bounds F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(level F n j db reg v:ℤ)+2196610000000*reg+4682640000000*v ≤
   10485659364*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,?_,?_⟩,?_⟩
 ·clear * - p3 hmon hbk hshZ
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(F:ℤ)≤4970250000*reg+240000000000000:=by linarith only[p3,hmon,hbk,hshZ,hq0,hh0]
  exact_mod_cast this
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(level F n j db reg v:ℤ)+2950*n+10050*((m-j:ℕ):ℤ)≤14100*1477540+299000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+40500*1477540+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+40500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)≤dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(level F n j db reg v:ℤ)<E+5*(11150*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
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
def sizeT60 (t:ℕ):=∑j∈a.d.keys,Fintype.card (TriangleT (a.mass60 j) t)
private theorem sizeT_one (t:ℕ) {j:List L} (hj:j∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT (a.mass60 j) t))≤3*(t+1)*100050*(a.d.wt j)^2:=by
 have h1:6*Fintype.card (TriangleT (a.mass60 j) t)≤3*(t+1)*(a.mass60 j*(a.mass60 j+1)):=by
  have:=rows_sizeT_le (a.mass60 j) t
  have h0:=Nat.mul_le_mul_left 3 this
  linarith only[h0]
 calc 2500000*(6*Fintype.card (TriangleT (a.mass60 j) t))
     ≤ 2500000*(3*(t+1)*(a.mass60 j*(a.mass60 j+1))):=Nat.mul_le_mul_left _ h1
   _ = 3*(t+1)*(2500000*(a.mass60 j*(a.mass60 j+1))):=by ring
   _ ≤ 3*(t+1)*(100050*(a.d.wt j)^2):=Nat.mul_le_mul_left _ (scale_bill _ (a.d.unit j hj))
   _ = 3*(t+1)*100050*(a.d.wt j)^2:=by ring
theorem sizeT_le (t:ℕ):2500000*(6*a.sizeT60 t)≤3*(t+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum fun j hj=>a.sizeT_one t hj
theorem sizeT_save_reg {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500):
 2500000*(6*a.sizeT60 364799000)+
  (3*(364799000+1)*213262500000+2500000*14099*14100*14101)≤
  3*(364799000+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.sizeT_one 364799000 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.mass60 k=14100:=by unfold mass60 scale;rw[hw]
 have htri:=rows_sizeT_eq 14100 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem sizeT_save_three {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000):
 2500000*(6*a.sizeT60 364799000)+
  (3*(364799000+1)*450000000000+2500000*19999*20000*20001)≤
  3*(364799000+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.sizeT_one 364799000 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.mass60 k=20000:=by unfold mass60 scale;rw[hw]
 have htri:=rows_sizeT_eq 20000 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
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
def threeSet60 (D:KerD45Data):Finset I:=
 Finset.univ.filter fun i=> D.k i=3
def oneLive60 (D:KerD45Data) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=> D.k i=1∧t.eval (BinaryIRSProfile.domain i)≠0
theorem oneLive_card60 (D:KerD45Data) (t:K[X]):(oneLive60 D t).card+Tloss47 D t=D.n1:=by
 unfold oneLive60 Tloss47 KerD45Data.n1
 have e:=Finset.card_filter_add_card_filter_not (s:=Finset.univ.filter fun i=>D.k i=1)
   (fun i=>t.eval (BinaryIRSProfile.domain i)=0)
 simp only[Finset.filter_filter] at e
 rw[add_comm] at e
 exact e
abbrev Rows60 (M:Finset L):Type:=
 (Σ v:places M,(b.d v.val).d.keys) ⊕ (Z₀ ⊕ J60 D t)
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def marks60 (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.d z.1.val).center60 z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 11150)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem billT60 (M:Finset L):
 Affine60.billT 364799000 (b.marks60 f h u₀ u₁ M)=
   (∑v∈places M,(b.d v).sizeT60 364799000)+
   Z₀.card*Fintype.card (TriangleT 11150 364799000)+
   Tloss47 D t*Fintype.card (TriangleT 20000 364799000):=by
 rw[Affine60.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.marks60 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.d x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.marks60 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=11150:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.marks60 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=Tloss47 D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.d x_1.val).mass60 x_2.val) 364799000))=
   ∑v∈places M,(b.d v).sizeT60 364799000:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.d v).sizeT60 364799000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.d i.val).mass60 k) 364799000))
 rw[hL]
include w
theorem save60 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.d v).sizeT60 364799000))+
  (3*(364799000+1)*213262500000+2500000*14099*14100*14101)*(regular D).card+
  (3*(364799000+1)*450000000000+2500000*19999*20000*20001)*D.n3 ≤
  3*(364799000+1)*100050*b.funds M:=by
 let Creg:=3*(364799000+1)*213262500000+2500000*14099*14100*14101
 let C3:=3*(364799000+1)*450000000000+2500000*19999*20000*20001
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(threeSet60 D).image (fun i=>some (x i))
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
  have:=x_inj (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
 have h3c:(threeSet60 D).card=D.n3:=by unfold threeSet60 KerD45Data.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.d v).sizeT60 364799000))+Creg*(regular D).card+C3*D.n3≤_
 rw[funds,valR,valR3,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d _).sizeT_save_reg mi mw
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by omega))).1 hk3
   exact (b.d _).sizeT_save_three mi mw
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d _).sizeT_le 364799000
theorem price60 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:Range (b.funds M) D.n0 (Tloss47 D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=crate (b.funds M) D.n0 (Tloss47 D t) r.natDegree (regular D).card D.n3
 Affine60.billT B.T (b.marks60 f h u₀ u₁ M)+
  Fintype.card (TriangleW 2790 (B.W+364799000*r.natDegree+20000*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply fieldEnough a
 dsimp only[crate]
 rw[b.billT60,zn]
 have sv:=b.save60 w cl kcap
 have htn:=rows_sizeT_eq 11150 364799000 (by decide)
 have htj:=rows_sizeT_eq 20000 364799000 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 11150 364799000))+D.n0*((11150-1)*11150*(11150+1))=D.n0*(3*11150*(11150+1)*(364799000+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 11150 364799000))+D.n0*((11150-1)*11150*(11150+1))
      = D.n0*(6*Fintype.card (TriangleT 11150 364799000)+(11150-1)*11150*(11150+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(Tloss47 D t*Fintype.card (TriangleT 20000 364799000))+Tloss47 D t*((20000-1)*20000*(20000+1))=Tloss47 D t*(3*20000*(20000+1)*(364799000+1)):=by
  calc 6*(Tloss47 D t*Fintype.card (TriangleT 20000 364799000))+Tloss47 D t*((20000-1)*20000*(20000+1))
      = Tloss47 D t*(6*Fintype.card (TriangleT 20000 364799000)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 linarith only[sv,hn,hj]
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
theorem insured3_60
 (m:∀i∈threeSet60 D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈threeSet60 D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.marks60 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marks60,Sum.elim_inl,Slot47.center60,Slot47.mass60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem insured1_60
 (m:∀i∈oneLive60 D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈oneLive60 D t):
 ∃k,4050≤k∧∃j,b.marks60 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.d (some (x i))).mass60 [y D i],by unfold Slot47.mass60 scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marks60,Sum.elim_inl,Slot47.center60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem insured0_60 (i:I) (hi:i∈Z₀):
 ∃j,b.marks60 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 11150:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem insuredJ_60 (i:I) (hi:i∈J60 D t):
 ∃j,b.marks60 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def bonus60 (T:Finset I) (n:ℕ) (v:L):ℕ:=if v∈T.image x then n else 0
def tally60 (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.d none).value60 i
 | some v=>(b.d (some v)).value60 i+bonus60 T 11150 v+bonus60 (J60 D t) 20000 v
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
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.active60 M).card≤200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card≤b.funds M:=by
  unfold funds
  rw[split_inf]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,←smul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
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
 b.reward M i+5*(11150*T.card+20000*Tloss47 D t)≤
  5*(b.tally60 T i none+∑v∈M,b.tally60 T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.d v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.d v).value60 i)] at z
 change b.reward M i≤_ at z
 simp only[tally60,Finset.sum_add_distrib,overlay60 _ w.grid]
 change _≤5*((b.d none).value60 i+
   ((∑v∈M,(b.d (some v)).value60 i)+11150*T.card+20000*Tloss47 D t))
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
abbrev box60 (M:Finset L):=crate (b.funds M) D.n0 (Tloss47 D t) r.natDegree (regular D).card D.n3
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
    exact Slot47.blank.zero_value (by rw[Slot47.self,ite_eq_right (show ¬Slot47.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact mark_dvd60 (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem sweep60 (N:Motion L (b.box60 M)) (m:N.m=2790)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.box60 M)→ L}
 (check:Meets (b.marks60 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.active60 M,IsCoprime (X-C x) G)
 (many:5*(b.box60 M).W<b.reward M i+5*(11150*T.card+20000*Tloss47 D t+2790*G.natDegree)):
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
 Range (b.funds M) D.n0 (Tloss47 D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem rebate60 (a:Graph47 D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:Account60 D r t u ix) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1477540≤good D P S t i Z₀+l+Tloss47 D t)
 (no:¬shade49 D r t u ix (1521+l+Tloss47 D t) k 510):
 b.Room60 M∧5*(b.box60 M).W<b.reward M i+5*(11150*l+20000*Tloss47 D t+2790*k):=by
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
  (Tloss47_t D a.tn) (Tloss47_n D t) b.lc (natDegree_le_of_dvd a.gt a.tn) money ?_ deg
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
 if q=1 then ⟨true,1140,9173334317,150,115,428850,11716262000,20887499165,0,0⟩ else ⟨true,1140,9173334317,150,115,428850,11716262000,35917956914,0,0⟩
theorem deficit60 {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+2950*z0.card+10050*z1.card≤14100*1477540+299000000)
 (k0:∀i∈z0,11150≤v i) (k1:∀i∈z1,4050≤v i) (k2:∀i:I,i∉z0→i∉z1→14100≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(7050:ℤ)*((T.card:ℤ)-1477540)≤299000000:=by
 have lb (i:I):14100≤v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 10050 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)≤2950*z0.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 10050 else 0)≤10050*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 10050 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem pay60 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.Room60 M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (oneLive60 D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤20000)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*364799000)
 (wt:weightedSupportDegree Q wY≤(b.box60 M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,11150≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈oneLive60 D t,4050≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉oneLive60 D t→14100≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 have sz:weightedSupportDegree Q wY≤21500000000:=wt.trans (ceiling ok)
 have debt:=ok.defic
 have h1c:=oneLive_card60 D t
 have hd:weightedSupportDegree Q wY+2950*z0.card+10050*(oneLive60 D t).card≤14100*1477540+299000000:=by
  rw[z0c]
  change weightedSupportDegree Q wY≤level _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4281999999900000000*q):=
  SliceTicket.lineOrder Q 7050 20000 (q*364799000) 21500000000 299000000
   (cap60 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>deficit60 (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4281999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
