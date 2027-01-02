import ProximityPrize.SubmissionBinaryLower.Line60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority:=high) "X" => Polynomial.X
section
def uud(F n j r reg n3:ℕ):ℕ:=
 (5930383372*1000000000000+1249017*F+3345076270000000*n+
  13661437860000000*j+243027250000000*r-
  1056572180000000*reg-2096702950000000*n3)/1000000000000
def cLg(F n j r reg n3:ℕ):Box:=⟨1048575,uud F n j r reg n3,16020,340000000,by decide⟩
structure ccp (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:uud F n j r reg n3+2950*n+6000*(n1-j)<=11284*1476421+325481600
theorem lll{F n j r k reg n3 n1:ℕ}(h:ccp F n j r k reg n3 n1):uud F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem ftD(F n j r reg n3:ℕ)(h56:reg+n3<=2097152):
 let L:=uud F n j r reg n3
 1000000000000*L+1056572180000000*reg+2096702950000000*n3 <=
   5930383372*1000000000000+1249017*F+3345076270000000*n+
   13661437860000000*j+243027250000000*r /\
 5930383372*1000000000000+1249017*F+3345076270000000*n+
   13661437860000000*j+243027250000000*r <
   1000000000000*(L+1)+1056572180000000*reg+2096702950000000*n3:=by
 dsimp only
 set S:=5930383372*1000000000000+1249017*F+3345076270000000*n+
   13661437860000000*j+243027250000000*r
 have hs:1056572180000000*reg+2096702950000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-1056572180000000*reg-2096702950000000*n3+1056572180000000*reg+2096702950000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-1056572180000000*reg-2096702950000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-1056572180000000*reg-2096702950000000*n3) (b:=1000000000000) (by decide)
 unfold uud
 constructor<;>linarith only[eq,hd1,hd2]
theorem lR2{F n j r k reg n3 n1:ℕ}(h:ccp F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(ftD F n j r reg n3 many).2
 omega
theorem lNM{F n j r k reg n3 n1 A:ℕ}(h:ccp F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    96178374864729037500000*(n1-j)+
    (3*(340000000+1)*178923662500000+2500000*11283*11284*11285)*reg+
    (3*(340000000+1)*262232400000000+2500000*17183*17184*17185)*n3 <=
    3*(340000000+1)*100050*F+
    2500000*((3*(340000000+1)*8334*8335-8333*8334*8335)*n+
             (3*(340000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 2790 (uud F n j r reg n3+340000000*r+16020*k) 1048575)<
 Fintype.card (Col (cLg F n j r reg n3)):=by
 have c:=a2m (cLg F n j r reg n3)
 simp only[cLg] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=ftD F n j r reg n3 h56
 have auZ:1048575*2790<=uud F n j r reg n3+340000000*r+16020*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2790 (uud F n j r reg n3+340000000*r+16020*k) 1048575 auZ
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith [Nat.zero_le F,Nat.zero_le n,Nat.zero_le n3,Nat.zero_le r,Nat.zero_le reg,Nat.zero_le j,Nat.zero_le (n1-j)]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial ubi NQ lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
open jZ ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] jF
open ubQ.ub2.ugW (amh VH aum)
variable {U:Finset K}{P S:K->K[X]}{r t u g:K[X]}{ix Di:ℕ}
variable {i:ℕ}
section
open ug2
section
theorem lvM{w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:fmJ ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:q<=dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+26420*1476421+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+26420*(l+j))(degree:db<=g+a):
 ccp F n j db (db+dt+ix) reg v m /\
 5*uud F n j db reg v<E+5*(8334*l+20000*j+2790*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain⟨hlo,_⟩:=ftD F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uud F n j db reg v:ℤ)+1056572180000000*reg+2096702950000000*v <=
   5930383372*1000000000000+1249017*F+3345076270000000*n+
   13661437860000000*j+243027250000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uud F n j db reg v:ℤ)+2950*n+6000*((m-j:ℕ):ℤ)<=11284*1476421+325481600:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+26420*1476421+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+26420*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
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
namespace KA
def cMo(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def u0i(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if cMo D v k/\24080<=a.d.wt k then a.d.wt k-14080 else a.d.wt k
def uq9(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,u0i a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold u0i
  split<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem hA3(D:kA)(v:Option L)(k:List L):
 (a.uq9 D v).d.wt k<=a.d.wt k:=by
 change u0i a D v k<=a.d.wt k
 unfold u0i
 split<;>omega
theorem l1U(D:kA)(v:Option L)(k:List L):
 (a.uq9 D v).UD k<=a.UD k:=by
 have h:=a.hA3 D v k
 unfold UD scale
 omega
theorem hUl(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.uq9 D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.l1U D v k
theorem egM{i:I}(hi:D.k i=2\/D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:24080<=t):
 (a.uq9 D (some (x i))).UD [y D i]=scale (t-14080):=by
 have h:cMo D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0i a D (some (x i)) [y D i])=_
 rw[u0i,hw,ite_eq_left ⟨h,ht⟩]
theorem fle{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.uq9 D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-14080):=by
 have h:cMo D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0i a D (some (x i)) [y D i])=_
 rw[u0i,ite_eq_left ⟨h,by omega⟩]
theorem cVw(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.uq9 D v).UD k) 340000000))<=3*(340000000+1)*100050*(a.d.wt k)^2:=by
 exact((a.uq9 D v).bcV 340000000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.hA3 D v k) _))
theorem i4f(D:kA)(v:Option L) :
 2500000*(6*(a.uq9 D v).uf3 340000000)<=3*(340000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.cVw D v hj
theorem mp8(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.uq9 D v).UD k=11284):
 2500000*(6*(a.uq9 D v).uf3 340000000)+
  (3*(340000000+1)*178923662500000+2500000*11283*11284*11285)<=
  3*(340000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.uq9 D v).UD j) 340000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.cVw D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 11284 340000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem mqg(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.uq9 D v).UD k=17184):
 2500000*(6*(a.uq9 D v).uf3 340000000)+
  (3*(340000000+1)*262232400000000+2500000*17183*17184*17185)<=
  3*(340000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.uq9 D v).UD j) 340000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.cVw D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 17184 340000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem mqY(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.uq9 D (some (x i))).uf3 340000000)+96178374864729037500000<=
  3*(340000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.uq9 D v).UD k) 340000000))+96178374864729037500000<=
      3*(340000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.uq9 D (some (x i))).UD [y D i]) 340000000))+_<=_
  rw[a.fle hi hw]
  change 40500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-14080)=b-2816:=by change scale (a.d.wt k-14080)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 5284 340000000 (by decide)
   rw[show (8100:ℕ)-2816=5284 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2816=5285+q by omega]
   have h1:=bEM (5285+q) 340000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.uq9 D v).UD j) 340000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.cVw D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
theorem i86(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:50500<=a.d.wt [y D i]):
 2500000*(6*(a.uq9 D (some (x i))).uf3 340000000)+(96178374864729037500000+3*(340000000+1)*100050*20000000*14)<=
  3*(340000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.uq9 D v).UD k) 340000000))+(96178374864729037500000+3*(340000000+1)*100050*20000000*14)<=
      3*(340000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.uq9 D (some (x i))).UD [y D i]) 340000000))+_<=_
  rw[a.fle hi (le_trans (by decide) hw)]
  change 50500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-14080)=b-2816:=by change scale (a.d.wt k-14080)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=10100
  ·rw[heq]
   have ht:=uk8 7284 340000000 (by decide)
   rw[show (10100:ℕ)-2816=7284 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 10101<=b by omega)
   rw[hq,show 10101+q-2816=7285+q by omega]
   have h1:=bEM (7285+q) 340000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.uq9 D v).UD j) 340000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.cVw D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev aP8(v:Option L):KA:=(b.d v).uq9 D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def us2(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.aP8 z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 8334)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem ljb(M:Finset L):
 ug2.aqR 340000000 (b.us2 f h u₀ u₁ M)=
   (∑v∈MA M,(b.aP8 v).uf3 340000000)+
   Z₀.card*Fintype.card (aak 8334 340000000)+
   Df D t*Fintype.card (aak 20000 340000000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.us2 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.aP8 x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us2 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=8334:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.us2 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.aP8 x_1.val).UD x_2.val) 340000000))=
   ∑v∈MA M,(b.aP8 v).uf3 340000000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.aP8 v).uf3 340000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.aP8 i.val).UD k) 340000000))
 rw[hL]
include w
theorem mlv(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.aP8 v).uf3 340000000))+
  (3*(340000000+1)*178923662500000+2500000*11283*11284*11285)*(regular D).card+
  (3*(340000000+1)*262232400000000+2500000*17183*17184*17185)*D.n3+
  96178374864729037500000*(ugf D t).card <=
  3*(340000000+1)*100050*b.b0i M 14:=by
 let Rk:=dHM D r (t^2*u) t
 let kO:=3*(340000000+1)*100050*20000000*14
 let Creg:=3*(340000000+1)*178923662500000+2500000*11283*11284*11285
 let C3:=3*(340000000+1)*262232400000000+2500000*17183*17184*17185
 let C1:ℕ:=96178374864729037500000
 let R1:=(ugf D t).image (fun i=>some (x i))
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆MA M:=by
  intro v hv
  obtain⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆MA M:=by
  intro v hv
  obtain⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR1:R1⊆MA M:=by
  intro v hv
  obtain⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have ckf:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=aer (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>aer (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko kA.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>aer (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈MA M,if v∈R then Creg else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈MA M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈MA M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>aer (Option.some.inj g))
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 have valK:kO*(aRh D r (t^2*u) t).card=∑v∈MA M,if v∈Rk then kO else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (fOW w),Finset.sum_const,fJB,smul_eq_mul,mul_comm]
 have hh:2500000*(6*(∑v∈MA M,(b.aP8 v).uf3 340000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card+kO*(aRh D r (t^2*u) t).card<=3*(340000000+1)*100050*b.ac8 M:=by
  rw[ac8,valR,valR3,valR1,valK,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  by_cases akD:v∈R1
  ·obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp akD
   obtain⟨hi1,ht⟩:=(Finset.mem_filter.mp hi).2
   have nv:some (x i)∉R:=by
    intro hh
    obtain⟨j,hj,he⟩:=Finset.mem_image.mp hh
    have eq:=aer (Option.some.inj he)
    subst j
    have hne:=(Finset.mem_filter.mp hj).2
    clear*-hi1 hne
    omega
   have n3:some (x i)∉R3:=by
    intro hh
    obtain⟨j,hj,he⟩:=Finset.mem_image.mp hh
    have eq:=aer (Option.some.inj he)
    subst j
    have hne:=(Finset.mem_filter.mp hj).2
    clear*-hi1 hne
    omega
   have yes:some (x i)∈R1:=Finset.mem_image.mpr ⟨i,hi,rfl⟩
   simp only[nv,n3,yes,ite_true,ite_false,Nat.add_zero]
   obtain⟨hk,hw,_⟩:=(b.alK i ht).2 hi1
   by_cases rich:some (x i)∈Rk
   ·rw[if_pos rich,Nat.add_assoc]
    exact(b.d _).i86 D hi1 hk (le_trans (by decide : (50500:ℕ)<=58000) (b.eri (iBh _ |>.mp rich)).2)
   ·rw[if_neg rich,Nat.add_zero]
    exact(b.d _).mqY D hi1 hk hw
  have nr:v∉Rk:=by
   intro hh
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hh
   have he:=(Finset.mem_filter.mp hi).2
   exact akD (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.1,he.2.1⟩,rfl⟩)
  rw[if_neg nr,Nat.add_zero,if_neg akD,Nat.add_zero]
  by_cases hR:v∈R
  ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
   simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
   obtain⟨mi,mw,_⟩:=b.HO i hi
   exact(b.d (some (x i))).mp8 D (some (x i)) mi mw ((b.d (some (x i))).egM (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
  ·by_cases h3:v∈R3
   ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
    obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
    have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
    obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
    exact(b.d (some (x i))).mqg D (some (x i)) mi mw ((b.d (some (x i))).egM (D:=D) (i:=i) (.inr hk3) mw (by decide))
   ·simp only[hR,h3,ite_false,Nat.add_zero]
    exact(b.d v).i4f D v
 dsimp only[kO,Creg,C3,C1] at hh
 have eq:=b.fIX w (rate:=14) (by decide)
 linarith only[hh,eq]
theorem lK9(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:ccp (b.b0i M 14) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=cLg (b.b0i M 14) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.us2 f h u₀ u₁ M)+
  Fintype.card (auO 2790 (B.W+340000000*r.natDegree+16020*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply lNM a (aGG D)
 dsimp only[cLg]
 rw[b.ljb,zn]
 have sv:=b.mlv w cl kcap
 have htn:=uk8 8334 340000000 (by decide)
 have htj:=uk8 20000 340000000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 8334 340000000))+D.n0*((8334-1)*8334*(8334+1))=D.n0*(3*8334*(8334+1)*(340000000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 8334 340000000))+D.n0*((8334-1)*8334*(8334+1))
      = D.n0*(6*Fintype.card (aak 8334 340000000)+(8334-1)*8334*(8334+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 340000000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(340000000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 340000000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 340000000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem lXu
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.us2 f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 11284:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).egM (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us2,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,aP8,mass,(m i hi).1,(m i hi).2]
 rfl
theorem lYi
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us2 f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 17184:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).egM (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us2,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,aP8,mass,(m i hi).1,(m i hi).2]
 rfl
theorem lYa
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,5284<=k/\∃j,b.us2 f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.aP8 (some (x i))).UD [y D i],by rw[aP8,KA.fle _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us2,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem lX2(i:I)(hi:i∈Z₀):
 ∃j,b.us2 f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 8334:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem lYo(i:I)(hi:i∈Nq D t):
 ∃j,b.us2 f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8d(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.aP8 v).OT i
theorem mkM(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.u8d M i+14080*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 14080 else 0)<=14080*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold acw u8d
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.cMo D v k)(sc:d.af0 i k):v∈V:=by
  obtain⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain⟨_,wt,bd⟩:=b.HO j inR
   have p:=bd i hi
   change (b.d (some (x j))).af0 i [y D j] at sc
   rw[KA.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:avJ D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact((b.alK j (a.clear j (by omega))).1 three).2.2 i hi sc
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).af0 i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact((b.alK j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>KA.cMo D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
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
 rw[KA.points,KA.points,mul_comm 14080,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.u0i d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.u0i
 by_cases sc:d.af0 i k<;>by_cases goal:KA.cMo D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5h(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.aP8 none).ugd i
 | some v=>(b.aP8 (some v)).ugd i+ukJ T 8334 v+ukJ (Nq D t) 20000 v
theorem l0V(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.u5h T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.aP8 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5h,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem lg7(M:Finset L)
 (h:ccp (b.b0i M 14) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.ac8 M:=by
  unfold ac8
  rw[aIB]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,<-smul_eq_mul,<-Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=lR2 h
 have small:(aRh D r (t^2*u) t).card<=2097152:=by
  simpa only[Finset.card_univ,BinaryIRSProfile.card_index] using (Finset.card_le_univ (aRh D r (t^2*u) t))
 unfold b0i at e
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem ltu(T:Finset I)(i:K):
 b.u8d M i+5*(8334*T.card+20000*Df D t)<=
  5*(b.u5h T i none+∑v∈M,b.u5h T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.aP8 v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.aP8 v).ugd i)] at z
 change b.u8d M i<=_ at z
 simp only[u5h,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.aP8 none).ugd i+
   ((∑v∈M,(b.aP8 (some v)).ugd i)+8334*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev bni(M:Finset L):=cLg (b.b0i M 14) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem hOp
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.us2 f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.u5h T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.aP8 v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.aP8 v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5h,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.hUl _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.aP8 (some (x m))).ugd i=0:=by
    apply KA.hUl
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem mKA(N:aJY L (b.bni M))(m:N.m=2790)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.bni M)->L}
 (check:aq9 (b.us2 f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.bni M).W<b.u8d M i+5*(8334*T.card+20000*Df D t+2790*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.u5h T i)
  (fun x hx e=>ex x (b.l0V T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.hOp f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.hOp f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.ltu w T i
 rw[m]
 omega
end
section
def edm(M:Finset L):Prop:=
 ccp (b.b0i M 14) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem mjE(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:ctu D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.edm M/\5*(b.bni M).W<b.u8d M i+5*(8334*l+20000*Df D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine lvM (a:=(S i).natDegree) ps wf (aGG D) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by
   have eq:=b.fIX w (rate:=14) (by decide)
   unfold ukt
   rw[Nat.add_right_comm (aK8 D r t u),Nat.add_sub_cancel]
   rw[Nat.mul_add 20000000,<-Nat.mul_assoc 20000000 14]
   norm_num [R,TK.H] at money eq ⊢
   clear*-money eq
   omega) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.mkM (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def i4V(q:ℕ):aax:=
 ⟨true,1000,11008001180,125,125,427721,10290567402,(if q=1 then 21296471430 else 37448748743),0,0⟩
theorem luF{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+2950*z0.card+6000*z1.card<=11284*1476421+325481600)
 (k0:∀i∈z0,8334<=v i)(k1:∀i∈z1,5284<=v i)(k2:∀i:I,i∉z0->i∉z1->11284<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5642:ℤ)*((T.card:ℤ)-1476421)<=325481600:=by
 have lb (i:I):11284<=v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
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
theorem jaw{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.edm M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=16020)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*340000000)
 (wt:tG Q wY<=(b.bni M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,8334<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,5284<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->11284<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (lll ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+2950*z0.card+6000*(ugf D t).card<=11284*1476421+325481600:=by
  rw[z0c]
  change tG Q wY<=uud _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 5642 16020 (q*340000000) 21500000000 325481600
   (i4V q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>luF (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
