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
def uug(F n j r reg n3:ℕ):ℕ:=
 (6465014764*1000000000000+1214152*F+4132329750000000*n+
  13173051870000000*j+43724030000000*r-
  909121730000000*reg-1804221350000000*n3)/1000000000000
def cLj(F n j r reg n3:ℕ):Box:=⟨1048575,uug F n j r reg n3,16480,380000000,by decide⟩
structure ccs (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:uug F n j r reg n3+1508*n+6000*(n1-j)<=11608*1476421+290560232
theorem llo{F n j r k reg n3 n1:ℕ}(h:ccs F n j r k reg n3 n1):uug F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem k3R(F n j r reg n3:ℕ)(h56:reg+n3<=2097152):
 let L:=uug F n j r reg n3
 1000000000000*L+909121730000000*reg+1804221350000000*n3 <=
   6465014764*1000000000000+1214152*F+4132329750000000*n+
   13173051870000000*j+43724030000000*r /\
 6465014764*1000000000000+1214152*F+4132329750000000*n+
   13173051870000000*j+43724030000000*r <
   1000000000000*(L+1)+909121730000000*reg+1804221350000000*n3:=by
 dsimp only
 set S:=6465014764*1000000000000+1214152*F+4132329750000000*n+
   13173051870000000*j+43724030000000*r
 have hs:909121730000000*reg+1804221350000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-909121730000000*reg-1804221350000000*n3+909121730000000*reg+1804221350000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-909121730000000*reg-1804221350000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-909121730000000*reg-1804221350000000*n3) (b:=1000000000000) (by decide)
 unfold uug
 constructor<;>linarith only[eq,hd1,hd2]
theorem lR5{F n j r k reg n3 n1:ℕ}(h:ccs F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(k3R F n j r reg n3 many).2
 omega
theorem lNP{F n j r k reg n3 n1 A:ℕ}(h:ccs F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    97434910230681757500000*(n1-j)+
    (3*(380000000+1)*160380332500000+2500000*11607*11608*11609)*reg+
    (3*(380000000+1)*234131070000000+2500000*17507*17508*17509)*n3 <=
    3*(380000000+1)*100050*F+
    2500000*((3*(380000000+1)*10100*10101-10099*10100*10101)*n+
             (3*(380000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 1200 (uug F n j r reg n3+380000000*r+16480*k) 1048575)<
 Fintype.card (Col (cLj F n j r reg n3)):=by
 have c:=a2m (cLj F n j r reg n3)
 simp only[cLj] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=k3R F n j r reg n3 h56
 have auZ:1048575*1200<=uug F n j r reg n3+380000000*r+16480*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 1200 (uug F n j r reg n3+380000000*r+16480*k) 1048575 auZ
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
theorem lvP{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:fmN ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+28040*1476421+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+28040*(l+j))(degree:db<=g+a):
 ccs F n j db (db+dt+ix) reg v m /\
 5*uug F n j db reg v<E+5*(10100*l+20000*j+1200*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain⟨hlo,_⟩:=k3R F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug F n j db reg v:ℤ)+909121730000000*reg+1804221350000000*v <=
   6465014764*1000000000000+1214152*F+4132329750000000*n+
   13173051870000000*j+43724030000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uug F n j db reg v:ℤ)+1508*n+6000*((m-j:ℕ):ℤ)<=11608*1476421+290560232:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+28040*1476421+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+28040*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uug F n j db reg v:ℤ)<E+5*(10100*l+20000*j+1200*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def cMr(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def u0l(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if cMr D v k/\22460<=a.d.wt k then a.d.wt k-12460 else a.d.wt k
def urC(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,u0l a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold u0l
  split<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem hA6(D:kA)(v:Option L)(k:List L):
 (a.urC D v).d.wt k<=a.d.wt k:=by
 change u0l a D v k<=a.d.wt k
 unfold u0l
 split<;>omega
theorem l1X(D:kA)(v:Option L)(k:List L):
 (a.urC D v).UD k<=a.UD k:=by
 have h:=a.hA6 D v k
 unfold UD scale
 omega
theorem hTz(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.urC D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.l1X D v k
theorem egP{i:I}(hi:D.k i=2\/D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:22460<=t):
 (a.urC D (some (x i))).UD [y D i]=scale (t-12460):=by
 have h:cMr D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0l a D (some (x i)) [y D i])=_
 rw[u0l,hw,ite_eq_left ⟨h,ht⟩]
theorem hBh{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.urC D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-12460):=by
 have h:cMr D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l a D (some (x i)) [y D i])=_
 rw[u0l,ite_eq_left ⟨h,by omega⟩]
theorem dHl(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.urC D v).UD k) 380000000))<=3*(380000000+1)*100050*(a.d.wt k)^2:=by
 exact((a.urC D v).bcV 380000000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.hA6 D v k) _))
theorem i4i(D:kA)(v:Option L) :
 2500000*(6*(a.urC D v).uf3 380000000)<=3*(380000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.dHl D v hj
theorem mqb(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.urC D v).UD k=11608):
 2500000*(6*(a.urC D v).uf3 380000000)+
  (3*(380000000+1)*160380332500000+2500000*11607*11608*11609)<=
  3*(380000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC D v).UD j) 380000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.dHl D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 11608 380000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem mrh(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.urC D v).UD k=17508):
 2500000*(6*(a.urC D v).uf3 380000000)+
  (3*(380000000+1)*234131070000000+2500000*17507*17508*17509)<=
  3*(380000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC D v).UD j) 380000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.dHl D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 17508 380000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem mq1(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.urC D (some (x i))).uf3 380000000)+97434910230681757500000<=
  3*(380000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.urC D v).UD k) 380000000))+97434910230681757500000<=
      3*(380000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.urC D (some (x i))).UD [y D i]) 380000000))+_<=_
  rw[a.hBh hi hw]
  change 40500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-12460)=b-2492:=by change scale (a.d.wt k-12460)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 5608 380000000 (by decide)
   rw[show (8100:ℕ)-2492=5608 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2492=5609+q by omega]
   have h1:=bEM (5609+q) 380000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC D v).UD j) 380000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.dHl D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev aQb(v:Option L):KA:=(b.d v).urC D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def us5(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.aQb z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10100)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem lje(M:Finset L):
 ug2.aqR 380000000 (b.us5 f h u₀ u₁ M)=
   (∑v∈MA M,(b.aQb v).uf3 380000000)+
   Z₀.card*Fintype.card (aak 10100 380000000)+
   Df D t*Fintype.card (aak 20000 380000000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.us5 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.aQb x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us5 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10100:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.us5 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.aQb x_1.val).UD x_2.val) 380000000))=
   ∑v∈MA M,(b.aQb v).uf3 380000000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.aQb v).uf3 380000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.aQb i.val).UD k) 380000000))
 rw[hL]
include w
theorem mly(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.aQb v).uf3 380000000))+
  (3*(380000000+1)*160380332500000+2500000*11607*11608*11609)*(regular D).card+
  (3*(380000000+1)*234131070000000+2500000*17507*17508*17509)*D.n3+
  97434910230681757500000*(ugf D t).card <=
  3*(380000000+1)*100050*b.ac8 M:=by
 let Creg:=3*(380000000+1)*160380332500000+2500000*11607*11608*11609
 let C3:=3*(380000000+1)*234131070000000+2500000*17507*17508*17509
 let C1:ℕ:=97434910230681757500000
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
 change 2500000*(6*(∑v∈MA M,(b.aQb v).uf3 380000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  exact(b.d _).mq1 D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).mqb D (some (x i)) mi mw ((b.d (some (x i))).egP (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).mrh D (some (x i)) mi mw ((b.d (some (x i))).egP (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).i4i D v
theorem lLc(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:ccs (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=cLj (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.us5 f h u₀ u₁ M)+
  Fintype.card (auO 1200 (B.W+380000000*r.natDegree+16480*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply lNP a (aGG D)
 dsimp only[cLj]
 rw[b.lje,zn]
 have sv:=b.mly w cl kcap
 have htn:=uk8 10100 380000000 (by decide)
 have htj:=uk8 20000 380000000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 10100 380000000))+D.n0*((10100-1)*10100*(10100+1))=D.n0*(3*10100*(10100+1)*(380000000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 10100 380000000))+D.n0*((10100-1)*10100*(10100+1))
      = D.n0*(6*Fintype.card (aak 10100 380000000)+(10100-1)*10100*(10100+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 380000000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(380000000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 380000000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 380000000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem lXx
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.us5 f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 11608:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).egP (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us5,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,aQb,mass,(m i hi).1,(m i hi).2]
 rfl
theorem lYl
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us5 f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 17508:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).egP (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us5,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,aQb,mass,(m i hi).1,(m i hi).2]
 rfl
theorem lYd
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,5608<=k/\∃j,b.us5 f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.aQb (some (x i))).UD [y D i],by rw[aQb,KA.hBh _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us5,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem lX5(i:I)(hi:i∈Z₀):
 ∃j,b.us5 f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 10100:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem lYr(i:I)(hi:i∈Nq D t):
 ∃j,b.us5 f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.aQb v).OT i
theorem mkP(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.u8g M i+12460*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 12460 else 0)<=12460*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold acw u8g
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.cMr D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.cMr D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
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
 rw[KA.points,KA.points,mul_comm 12460,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.u0l d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.u0l
 by_cases sc:d.af0 i k<;>by_cases goal:KA.cMr D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5k(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.aQb none).ugd i
 | some v=>(b.aQb (some v)).ugd i+ukJ T 10100 v+ukJ (Nq D t) 20000 v
theorem l0Y(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.u5k T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.aQb (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem lha(M:Finset L)
 (h:ccs (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=lR5 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem ltx(T:Finset I)(i:K):
 b.u8g M i+5*(10100*T.card+20000*Df D t)<=
  5*(b.u5k T i none+∑v∈M,b.u5k T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.aQb v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.aQb v).ugd i)] at z
 change b.u8g M i<=_ at z
 simp only[u5k,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.aQb none).ugd i+
   ((∑v∈M,(b.aQb (some v)).ugd i)+10100*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev bnl(M:Finset L):=cLj (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem hOt
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.us5 f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.u5k T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.aQb v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.aQb v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.hTz _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.aQb (some (x m))).ugd i=0:=by
    apply KA.hTz
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem mKD(N:aJY L (b.bnl M))(m:N.m=1200)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.bnl M)->L}
 (check:aq9 (b.us5 f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.bnl M).W<b.u8g M i+5*(10100*T.card+20000*Df D t+1200*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.u5k T i)
  (fun x hx e=>ex x (b.l0Y T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.hOt f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.hOt f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.ltx w T i
 rw[m]
 omega
end
section
def edp(M:Finset L):Prop:=
 ccs (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem mjH(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:cty D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.edp M/\5*(b.bnl M).W<b.u8g M i+5*(10100*l+20000*Df D t+1200*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine lvP (a:=(S i).natDegree) ps wf (aGG D) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.mkP (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def i4Y(q:ℕ):aax:=
 ⟨true,894,10345865771,133,139,427707,9188461891,(if q=1 then 19532230510 else 34471319658),0,0⟩
theorem luI{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+1508*z0.card+6000*z1.card<=11608*1476421+290560232)
 (k0:∀i∈z0,10100<=v i)(k1:∀i∈z1,5608<=v i)(k2:∀i:I,i∉z0->i∉z1->11608<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5804:ℤ)*((T.card:ℤ)-1476421)<=290560232:=by
 have lb (i:I):11608<=v i+(if i∈z0 then 1508 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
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
theorem jaz{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.edp M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=16480)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*380000000)
 (wt:tG Q wY<=(b.bnl M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10100<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,5608<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->11608<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (llo ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+1508*z0.card+6000*(ugf D t).card<=11608*1476421+290560232:=by
  rw[z0c]
  change tG Q wY<=uug _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 5804 16480 (q*380000000) 21500000000 290560232
   (i4Y q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>luI (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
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
def bnA(F n j r reg n3:ℕ):ℕ:=
 (7272214036*1000000000000+1164689*F+3825793620000000*n+
  12468717120000000*j+116468850000000*r-
  700271560000000*reg-1389966140000000*n3)/1000000000000
def cvZ(F n j r reg n3:ℕ):Box:=⟨1048575,bnA F n j r reg n3,17180,339828630,by decide⟩
structure cbB (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:bnA F n j r reg n3+1950*n+6000*(n1-j)<=12100*1476421+326995900
theorem iZv{F n j r k reg n3 n1:ℕ}(h:cbB F n j r k reg n3 n1):bnA F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem iZi(F n j r reg n3:ℕ)(h56:reg+n3<=2097152):
 let L:=bnA F n j r reg n3
 1000000000000*L+700271560000000*reg+1389966140000000*n3 <=
   7272214036*1000000000000+1164689*F+3825793620000000*n+
   12468717120000000*j+116468850000000*r /\
 7272214036*1000000000000+1164689*F+3825793620000000*n+
   12468717120000000*j+116468850000000*r <
   1000000000000*(L+1)+700271560000000*reg+1389966140000000*n3:=by
 dsimp only
 set S:=7272214036*1000000000000+1164689*F+3825793620000000*n+
   12468717120000000*j+116468850000000*r
 have hs:700271560000000*reg+1389966140000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-700271560000000*reg-1389966140000000*n3+700271560000000*reg+1389966140000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-700271560000000*reg-1389966140000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-700271560000000*reg-1389966140000000*n3) (b:=1000000000000) (by decide)
 unfold bnA
 constructor<;>linarith only[eq,hd1,hd2]
theorem iZ7{F n j r k reg n3 n1:ℕ}(h:cbB F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(iZi F n j r reg n3 many).2
 omega
theorem iZ1{F n j r k reg n3 n1 A:ℕ}(h:cbB F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    72452129282416162500000*(n1-j)+
    (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)*reg+
    (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)*n3 <=
    3*(339828630+1)*100050*F+
    2500000*((3*(339828630+1)*10150*10151-10149*10150*10151)*n+
             (3*(339828630+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 2000 (bnA F n j r reg n3+339828630*r+17180*k) 1048575)<
 Fintype.card (Col (cvZ F n j r reg n3)):=by
 have c:=a2m (cvZ F n j r reg n3)
 simp only[cvZ] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=iZi F n j r reg n3 h56
 have auZ:1048575*2000<=bnA F n j r reg n3+339828630*r+17180*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2000 (bnA F n j r reg n3+339828630*r+17180*k) 1048575 auZ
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
theorem iZT{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:eza ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+30500*1476421+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+30500*(l+j))(degree:db<=g+a):
 cbB F n j db (db+dt+ix) reg v m /\
 5*bnA F n j db reg v<E+5*(10150*l+20000*j+2000*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain⟨hlo,_⟩:=iZi F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(bnA F n j db reg v:ℤ)+700271560000000*reg+1389966140000000*v <=
   7272214036*1000000000000+1164689*F+3825793620000000*n+
   12468717120000000*j+116468850000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(bnA F n j db reg v:ℤ)+1950*n+6000*((m-j:ℕ):ℤ)<=12100*1476421+326995900:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+30500*1476421+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+30500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(bnA F n j db reg v:ℤ)<E+5*(10150*l+20000*j+2000*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def cv4(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def bH3(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if cv4 D v k/\20000<=a.d.wt k then a.d.wt k-10000 else a.d.wt k
def aZQ(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,bH3 a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold bH3
  split<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem f3K(D:kA)(v:Option L)(k:List L):
 (a.aZQ D v).d.wt k<=a.d.wt k:=by
 change bH3 a D v k<=a.d.wt k
 unfold bH3
 split<;>omega
theorem i0z(D:kA)(v:Option L)(k:List L):
 (a.aZQ D v).UD k<=a.UD k:=by
 have h:=a.f3K D v k
 unfold UD scale
 omega
theorem f4a(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.aZQ D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.i0z D v k
theorem dDW{i:I}(hi:D.k i=2\/D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:20000<=t):
 (a.aZQ D (some (x i))).UD [y D i]=scale (t-10000):=by
 have h:cv4 D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (bH3 a D (some (x i)) [y D i])=_
 rw[bH3,hw,ite_eq_left ⟨h,ht⟩]
theorem f3O{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.aZQ D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-10000):=by
 have h:cv4 D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (bH3 a D (some (x i)) [y D i])=_
 rw[bH3,ite_eq_left ⟨h,by omega⟩]
theorem dyK(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.aZQ D v).UD k) 339828630))<=3*(339828630+1)*100050*(a.d.wt k)^2:=by
 exact((a.aZQ D v).bcV 339828630 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.f3K D v k) _))
theorem iDB(D:kA)(v:Option L) :
 2500000*(6*(a.aZQ D v).uf3 339828630)<=3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.dyK D v hj
theorem i0X(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.aZQ D v).UD k=12100):
 2500000*(6*(a.aZQ D v).uf3 339828630)+
  (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.aZQ D v).UD j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.dyK D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 12100 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem i05(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.aZQ D v).UD k=18000):
 2500000*(6*(a.aZQ D v).uf3 339828630)+
  (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.aZQ D v).UD j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.dyK D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18000 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPv76S(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.aZQ D (some (x i))).uf3 339828630)+72452129282416162500000<=
  3*(339828630+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.aZQ D v).UD k) 339828630))+72452129282416162500000<=
      3*(339828630+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.aZQ D (some (x i))).UD [y D i]) 339828630))+_<=_
  rw[a.f3O hi hw]
  change 40500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-10000)=b-2000:=by change scale (a.d.wt k-10000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6100 339828630 (by decide)
   rw[show (8100:ℕ)-2000=6100 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2000=6101+q by omega]
   have h1:=bEM (6101+q) 339828630
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.aZQ D v).UD j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.dyK D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev aO3(v:Option L):KA:=(b.d v).aZQ D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def a9F(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.aO3 z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10150)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem iZr(M:Finset L):
 ug2.aqR 339828630 (b.a9F f h u₀ u₁ M)=
   (∑v∈MA M,(b.aO3 v).uf3 339828630)+
   Z₀.card*Fintype.card (aak 10150 339828630)+
   Df D t*Fintype.card (aak 20000 339828630):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.a9F f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.aO3 x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.a9F f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10150:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.a9F f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.aO3 x_1.val).UD x_2.val) 339828630))=
   ∑v∈MA M,(b.aO3 v).uf3 339828630:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.aO3 v).uf3 339828630)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.aO3 i.val).UD k) 339828630))
 rw[hL]
include w
theorem i0M(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.aO3 v).uf3 339828630))+
  (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)*(regular D).card+
  (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)*D.n3+
  72452129282416162500000*(ugf D t).card <=
  3*(339828630+1)*100050*b.ac8 M:=by
 let Creg:=3*(339828630+1)*131218262500000+2500000*12099*12100*12101
 let C3:=3*(339828630+1)*190455000000000+2500000*17999*18000*18001
 let C1:ℕ:=72452129282416162500000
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
 change 2500000*(6*(∑v∈MA M,(b.aO3 v).uf3 339828630))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  exact(b.d _).uDPv76S D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).i0X D (some (x i)) mi mw ((b.d (some (x i))).dDW (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).i05 D (some (x i)) mi mw ((b.d (some (x i))).dDW (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).iDB D v
theorem iZX(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:cbB (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=cvZ (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.a9F f h u₀ u₁ M)+
  Fintype.card (auO 2000 (B.W+339828630*r.natDegree+17180*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply iZ1 a (aGG D)
 dsimp only[cvZ]
 rw[b.iZr,zn]
 have sv:=b.i0M w cl kcap
 have htn:=uk8 10150 339828630 (by decide)
 have htj:=uk8 20000 339828630 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 10150 339828630))+D.n0*((10150-1)*10150*(10150+1))=D.n0*(3*10150*(10150+1)*(339828630+1)):=by
  calc 6*(D.n0*Fintype.card (aak 10150 339828630))+D.n0*((10150-1)*10150*(10150+1))
      = D.n0*(6*Fintype.card (aak 10150 339828630)+(10150-1)*10150*(10150+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 339828630))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(339828630+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 339828630))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 339828630)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem i0b
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.a9F f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 12100:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).dDW (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[a9F,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,aO3,mass,(m i hi).1,(m i hi).2]
 rfl
theorem i0n
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.a9F f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 18000:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).dDW (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[a9F,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,aO3,mass,(m i hi).1,(m i hi).2]
 rfl
theorem i0j
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,6100<=k/\∃j,b.a9F f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.aO3 (some (x i))).UD [y D i],by rw[aO3,KA.f3O _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[a9F,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem i0f(i:I)(hi:i∈Z₀):
 ∃j,b.a9F f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 10150:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem i0r(i:I)(hi:i∈Nq D t):
 ∃j,b.a9F f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def ce9(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.aO3 v).OT i
theorem i0I(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.ce9 M i+10000*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 10000 else 0)<=10000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold acw ce9
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.cv4 D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.cv4 D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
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
 rw[KA.points,KA.points,mul_comm 10000,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.bH3 d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.bH3
 by_cases sc:d.af0 i k<;>by_cases goal:KA.cv4 D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def b2G(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.aO3 none).ugd i
 | some v=>(b.aO3 (some v)).ugd i+ukJ T 10150 v+ukJ (Nq D t) 20000 v
theorem i0v(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.b2G T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.aO3 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[b2G,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem iZn(M:Finset L)
 (h:cbB (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=iZ7 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem iZG(T:Finset I)(i:K):
 b.ce9 M i+5*(10150*T.card+20000*Df D t)<=
  5*(b.b2G T i none+∑v∈M,b.b2G T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.aO3 v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.aO3 v).ugd i)] at z
 change b.ce9 M i<=_ at z
 simp only[b2G,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.aO3 none).ugd i+
   ((∑v∈M,(b.aO3 (some v)).ugd i)+10150*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev bmk(M:Finset L):=cvZ (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem f3S
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.a9F f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.b2G T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.aO3 v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.aO3 v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[b2G,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.f4a _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.aO3 (some (x m))).ugd i=0:=by
    apply KA.f4a
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem i09(N:aJY L (b.bmk M))(m:N.m=2000)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.bmk M)->L}
 (check:aq9 (b.a9F f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.bmk M).W<b.ce9 M i+5*(10150*T.card+20000*Df D t+2000*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.b2G T i)
  (fun x hx e=>ex x (b.i0v T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.f3S f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.f3S f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.iZG w T i
 rw[m]
 omega
end
section
def dDR(M:Finset L):Prop:=
 cbB (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem i0E(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:crH D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.dDR M/\5*(b.bmk M).W<b.ce9 M i+5*(10150*l+20000*Df D t+2000*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine iZT (a:=(S i).natDegree) ps wf (aGG D) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.i0I (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def iEw(q:ℕ):aax:=
 ⟨true,1006,10584616519,130,125,427721,10338371191,(if q=1 then 20920890558 else 36673685104),0,0⟩
theorem iZP{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+1950*z0.card+6000*z1.card<=12100*1476421+326995900)
 (k0:∀i∈z0,10150<=v i)(k1:∀i∈z1,6100<=v i)(k2:∀i:I,i∉z0->i∉z1->12100<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6050:ℤ)*((T.card:ℤ)-1476421)<=326995900:=by
 have lb (i:I):12100<=v i+(if i∈z0 then 1950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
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
theorem iHe{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.dDR M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=17180)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*339828630)
 (wt:tG Q wY<=(b.bmk M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10150<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6100<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->12100<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (iZv ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+1950*z0.card+6000*(ugf D t).card<=12100*1476421+326995900:=by
  rw[z0c]
  change tG Q wY<=bnA _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 6050 17180 (q*339828630) 21500000000 326995900
   (iEw q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>iZP (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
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
def bnB(F n j r reg n3:ℕ):ℕ:=
 (8646313542*1000000000000+1088771*F+4477454340000000*n+
  11354177810000000*j+2794570000000*r-
  377132240000000*reg-749001630000000*n3)/1000000000000
def cv1(F n j r reg n3:ℕ):Box:=⟨1048575,bnB F n j r reg n3,18378,364799000,by decide⟩
structure cbC (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:bnB F n j r reg n3+816*n+6000*(n1-j)<=12950*1476421+305203050
theorem iZw{F n j r k reg n3 n1:ℕ}(h:cbC F n j r k reg n3 n1):bnB F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem iZj(F n j r reg n3:ℕ)(h56:reg+n3<=2097152):
 let L:=bnB F n j r reg n3
 1000000000000*L+377132240000000*reg+749001630000000*n3 <=
   8646313542*1000000000000+1088771*F+4477454340000000*n+
   11354177810000000*j+2794570000000*r /\
 8646313542*1000000000000+1088771*F+4477454340000000*n+
   11354177810000000*j+2794570000000*r <
   1000000000000*(L+1)+377132240000000*reg+749001630000000*n3:=by
 dsimp only
 set S:=8646313542*1000000000000+1088771*F+4477454340000000*n+
   11354177810000000*j+2794570000000*r
 have hs:377132240000000*reg+749001630000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-377132240000000*reg-749001630000000*n3+377132240000000*reg+749001630000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-377132240000000*reg-749001630000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-377132240000000*reg-749001630000000*n3) (b:=1000000000000) (by decide)
 unfold bnB
 constructor<;>linarith only[eq,hd1,hd2]
theorem iZ8{F n j r k reg n3 n1:ℕ}(h:cbC F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(iZj F n j r reg n3 many).2
 omega
theorem iZ2{F n j r k reg n3 n1 A:ℕ}(h:cbC F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    47424768665757787500000*(n1-j)+
    (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)*reg+
    (3*(364799000+1)*112146625000000+2500000*18849*18850*18851)*n3 <=
    3*(364799000+1)*100050*F+
    2500000*((3*(364799000+1)*12134*12135-12133*12134*12135)*n+
             (3*(364799000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 320 (bnB F n j r reg n3+364799000*r+18378*k) 1048575)<
 Fintype.card (Col (cv1 F n j r reg n3)):=by
 have c:=a2m (cv1 F n j r reg n3)
 simp only[cv1] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=iZj F n j r reg n3 h56
 have auZ:1048575*320<=bnB F n j r reg n3+364799000*r+18378*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 320 (bnB F n j r reg n3+364799000*r+18378*k) 1048575 auZ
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
theorem iZU{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:ezb ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+34750*1476421+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+34750*(l+j))(degree:db<=g+a):
 cbC F n j db (db+dt+ix) reg v m /\
 5*bnB F n j db reg v<E+5*(12134*l+20000*j+320*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain⟨hlo,_⟩:=iZj F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(bnB F n j db reg v:ℤ)+377132240000000*reg+749001630000000*v <=
   8646313542*1000000000000+1088771*F+4477454340000000*n+
   11354177810000000*j+2794570000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(bnB F n j db reg v:ℤ)+816*n+6000*((m-j:ℕ):ℤ)<=12950*1476421+305203050:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+34750*1476421+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+34750*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(bnB F n j db reg v:ℤ)<E+5*(12134*l+20000*j+320*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def cv5(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def bH4(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if cv5 D v k/\15750<=a.d.wt k then a.d.wt k-5750 else a.d.wt k
def aZR(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,bH4 a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold bH4
  split<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem f3L(D:kA)(v:Option L)(k:List L):
 (a.aZR D v).d.wt k<=a.d.wt k:=by
 change bH4 a D v k<=a.d.wt k
 unfold bH4
 split<;>omega
theorem i0A(D:kA)(v:Option L)(k:List L):
 (a.aZR D v).UD k<=a.UD k:=by
 have h:=a.f3L D v k
 unfold UD scale
 omega
theorem f4b(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.aZR D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.i0A D v k
theorem dDX{i:I}(hi:D.k i=2\/D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:15750<=t):
 (a.aZR D (some (x i))).UD [y D i]=scale (t-5750):=by
 have h:cv5 D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (bH4 a D (some (x i)) [y D i])=_
 rw[bH4,hw,ite_eq_left ⟨h,ht⟩]
theorem f3P{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.aZR D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-5750):=by
 have h:cv5 D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (bH4 a D (some (x i)) [y D i])=_
 rw[bH4,ite_eq_left ⟨h,by omega⟩]
theorem dyL(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.aZR D v).UD k) 364799000))<=3*(364799000+1)*100050*(a.d.wt k)^2:=by
 exact((a.aZR D v).bcV 364799000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.f3L D v k) _))
theorem iDC(D:kA)(v:Option L) :
 2500000*(6*(a.aZR D v).uf3 364799000)<=3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.dyL D v hj
theorem i0Y(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.aZR D v).UD k=12950):
 2500000*(6*(a.aZR D v).uf3 364799000)+
  (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.aZR D v).UD j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.dyL D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 12950 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem i06(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.aZR D v).UD k=18850):
 2500000*(6*(a.aZR D v).uf3 364799000)+
  (3*(364799000+1)*112146625000000+2500000*18849*18850*18851)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.aZR D v).UD j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.dyL D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18850 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem i02(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.aZR D (some (x i))).uf3 364799000)+47424768665757787500000<=
  3*(364799000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.aZR D v).UD k) 364799000))+47424768665757787500000<=
      3*(364799000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.aZR D (some (x i))).UD [y D i]) 364799000))+_<=_
  rw[a.f3P hi hw]
  change 40500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-5750)=b-1150:=by change scale (a.d.wt k-5750)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6950 364799000 (by decide)
   rw[show (8100:ℕ)-1150=6950 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-1150=6951+q by omega]
   have h1:=bEM (6951+q) 364799000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.aZR D v).UD j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.dyL D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev aO4(v:Option L):KA:=(b.d v).aZR D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def a9G(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.aO4 z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 12134)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem iZs(M:Finset L):
 ug2.aqR 364799000 (b.a9G f h u₀ u₁ M)=
   (∑v∈MA M,(b.aO4 v).uf3 364799000)+
   Z₀.card*Fintype.card (aak 12134 364799000)+
   Df D t*Fintype.card (aak 20000 364799000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.a9G f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.aO4 x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.a9G f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=12134:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.a9G f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.aO4 x_1.val).UD x_2.val) 364799000))=
   ∑v∈MA M,(b.aO4 v).uf3 364799000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.aO4 v).uf3 364799000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.aO4 i.val).UD k) 364799000))
 rw[hL]
include w
theorem i0N(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.aO4 v).uf3 364799000))+
  (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)*(regular D).card+
  (3*(364799000+1)*112146625000000+2500000*18849*18850*18851)*D.n3+
  47424768665757787500000*(ugf D t).card <=
  3*(364799000+1)*100050*b.ac8 M:=by
 let Creg:=3*(364799000+1)*77984887500000+2500000*12949*12950*12951
 let C3:=3*(364799000+1)*112146625000000+2500000*18849*18850*18851
 let C1:ℕ:=47424768665757787500000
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
 change 2500000*(6*(∑v∈MA M,(b.aO4 v).uf3 364799000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  exact(b.d _).i02 D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).i0Y D (some (x i)) mi mw ((b.d (some (x i))).dDX (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).i06 D (some (x i)) mi mw ((b.d (some (x i))).dDX (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).iDC D v
theorem iZY(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:cbC (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=cv1 (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.a9G f h u₀ u₁ M)+
  Fintype.card (auO 320 (B.W+364799000*r.natDegree+18378*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply iZ2 a (aGG D)
 dsimp only[cv1]
 rw[b.iZs,zn]
 have sv:=b.i0N w cl kcap
 have htn:=uk8 12134 364799000 (by decide)
 have htj:=uk8 20000 364799000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 12134 364799000))+D.n0*((12134-1)*12134*(12134+1))=D.n0*(3*12134*(12134+1)*(364799000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 12134 364799000))+D.n0*((12134-1)*12134*(12134+1))
      = D.n0*(6*Fintype.card (aak 12134 364799000)+(12134-1)*12134*(12134+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 364799000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(364799000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 364799000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 364799000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem i0c
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.a9G f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 12950:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).dDX (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[a9G,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,aO4,mass,(m i hi).1,(m i hi).2]
 rfl
theorem i0o
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.a9G f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 18850:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).dDX (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[a9G,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,aO4,mass,(m i hi).1,(m i hi).2]
 rfl
theorem i0k
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,6950<=k/\∃j,b.a9G f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.aO4 (some (x i))).UD [y D i],by rw[aO4,KA.f3P _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[a9G,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem i0g(i:I)(hi:i∈Z₀):
 ∃j,b.a9G f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 12134:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem i0s(i:I)(hi:i∈Nq D t):
 ∃j,b.a9G f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def cfa(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.aO4 v).OT i
theorem i0J(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.cfa M i+5750*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 5750 else 0)<=5750*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold acw cfa
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.cv5 D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.cv5 D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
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
 rw[KA.points,KA.points,mul_comm 5750,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.bH4 d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.bH4
 by_cases sc:d.af0 i k<;>by_cases goal:KA.cv5 D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def b2H(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.aO4 none).ugd i
 | some v=>(b.aO4 (some v)).ugd i+ukJ T 12134 v+ukJ (Nq D t) 20000 v
theorem i0w(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.b2H T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.aO4 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[b2H,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem iZo(M:Finset L)
 (h:cbC (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=iZ8 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem iZH(T:Finset I)(i:K):
 b.cfa M i+5*(12134*T.card+20000*Df D t)<=
  5*(b.b2H T i none+∑v∈M,b.b2H T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.aO4 v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.aO4 v).ugd i)] at z
 change b.cfa M i<=_ at z
 simp only[b2H,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.aO4 none).ugd i+
   ((∑v∈M,(b.aO4 (some v)).ugd i)+12134*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev bml(M:Finset L):=cv1 (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem f3T
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.a9G f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.b2H T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.aO4 v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.aO4 v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[b2H,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.f4b _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.aO4 (some (x m))).ugd i=0:=by
    apply KA.f4b
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem i1a(N:aJY L (b.bml M))(m:N.m=320)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.bml M)->L}
 (check:aq9 (b.a9G f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.bml M).W<b.cfa M i+5*(12134*T.card+20000*Df D t+320*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.b2H T i)
  (fun x hx e=>ex x (b.i0w T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.f3T f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.f3T f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.iZH w T i
 rw[m]
 omega
end
section
def dDS(M:Finset L):Prop:=
 cbC (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem i0F(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:crI D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.dDS M/\5*(b.bml M).W<b.cfa M i+5*(12134*l+20000*Df D t+320*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine iZU (a:=(S i).natDegree) ps wf (aGG D) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.i0J (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def iEx(q:ℕ):aax:=
 ⟨true,939,9828572482,140,134,427712,9650612250,(if q=1 then 19477087580 else 34129958619),0,0⟩
theorem iZQ{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+816*z0.card+6000*z1.card<=12950*1476421+305203050)
 (k0:∀i∈z0,12134<=v i)(k1:∀i∈z1,6950<=v i)(k2:∀i:I,i∉z0->i∉z1->12950<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6475:ℤ)*((T.card:ℤ)-1476421)<=305203050:=by
 have lb (i:I):12950<=v i+(if i∈z0 then 816 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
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
theorem iHf{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.dDS M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=18378)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*364799000)
 (wt:tG Q wY<=(b.bml M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,12134<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6950<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->12950<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (iZw ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+816*z0.card+6000*(ugf D t).card<=12950*1476421+305203050:=by
  rw[z0c]
  change tG Q wY<=bnB _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 6475 18378 (q*364799000) 21500000000 305203050
   (iEx q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>iZQ (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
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
def bnC(F n j r reg n3:ℕ):ℕ:=
 (7272211755*1000000000000+1164689*F+4568740160000000*n+
  12468712910000000*j+1683300000000*r-
  700271320000000*reg-1389965670000000*n3)/1000000000000
def cv2(F n j r reg n3:ℕ):Box:=⟨1048575,bnC F n j r reg n3,17180,339828630,by decide⟩
structure cbD (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:bnC F n j r reg n3+762*n+6000*(n1-j)<=12100*1476421+326995900
theorem iZx{F n j r k reg n3 n1:ℕ}(h:cbD F n j r k reg n3 n1):bnC F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem iZk(F n j r reg n3:ℕ)(h56:reg+n3<=2097152):
 let L:=bnC F n j r reg n3
 1000000000000*L+700271320000000*reg+1389965670000000*n3 <=
   7272211755*1000000000000+1164689*F+4568740160000000*n+
   12468712910000000*j+1683300000000*r /\
 7272211755*1000000000000+1164689*F+4568740160000000*n+
   12468712910000000*j+1683300000000*r <
   1000000000000*(L+1)+700271320000000*reg+1389965670000000*n3:=by
 dsimp only
 set S:=7272211755*1000000000000+1164689*F+4568740160000000*n+
   12468712910000000*j+1683300000000*r
 have hs:700271320000000*reg+1389965670000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-700271320000000*reg-1389965670000000*n3+700271320000000*reg+1389965670000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-700271320000000*reg-1389965670000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-700271320000000*reg-1389965670000000*n3) (b:=1000000000000) (by decide)
 unfold bnC
 constructor<;>linarith only[eq,hd1,hd2]
theorem iZ9{F n j r k reg n3 n1:ℕ}(h:cbD F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(iZk F n j r reg n3 many).2
 omega
theorem iZ3{F n j r k reg n3 n1 A:ℕ}(h:cbD F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    72452129282416162500000*(n1-j)+
    (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)*reg+
    (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)*n3 <=
    3*(339828630+1)*100050*F+
    2500000*((3*(339828630+1)*11338*11339-11337*11338*11339)*n+
             (3*(339828630+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 240 (bnC F n j r reg n3+339828630*r+17180*k) 1048575)<
 Fintype.card (Col (cv2 F n j r reg n3)):=by
 have c:=a2m (cv2 F n j r reg n3)
 simp only[cv2] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=iZk F n j r reg n3 h56
 have auZ:1048575*240<=bnC F n j r reg n3+339828630*r+17180*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 240 (bnC F n j r reg n3+339828630*r+17180*k) 1048575 auZ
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
theorem iZV{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:ezc ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+30500*1476421+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+30500*(l+j))(degree:db<=g+a):
 cbD F n j db (db+dt+ix) reg v m /\
 5*bnC F n j db reg v<E+5*(11338*l+20000*j+240*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain⟨hlo,_⟩:=iZk F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(bnC F n j db reg v:ℤ)+700271320000000*reg+1389965670000000*v <=
   7272211755*1000000000000+1164689*F+4568740160000000*n+
   12468712910000000*j+1683300000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(bnC F n j db reg v:ℤ)+762*n+6000*((m-j:ℕ):ℤ)<=12100*1476421+326995900:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+30500*1476421+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+30500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(bnC F n j db reg v:ℤ)<E+5*(11338*l+20000*j+240*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def cv6(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def bH5(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if cv6 D v k/\20000<=a.d.wt k then a.d.wt k-10000 else a.d.wt k
def aZS(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,bH5 a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold bH5
  split<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem f3M(D:kA)(v:Option L)(k:List L):
 (a.aZS D v).d.wt k<=a.d.wt k:=by
 change bH5 a D v k<=a.d.wt k
 unfold bH5
 split<;>omega
theorem i0B(D:kA)(v:Option L)(k:List L):
 (a.aZS D v).UD k<=a.UD k:=by
 have h:=a.f3M D v k
 unfold UD scale
 omega
theorem f4c(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.aZS D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.i0B D v k
theorem dDY{i:I}(hi:D.k i=2\/D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:20000<=t):
 (a.aZS D (some (x i))).UD [y D i]=scale (t-10000):=by
 have h:cv6 D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (bH5 a D (some (x i)) [y D i])=_
 rw[bH5,hw,ite_eq_left ⟨h,ht⟩]
theorem f3Q{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.aZS D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-10000):=by
 have h:cv6 D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (bH5 a D (some (x i)) [y D i])=_
 rw[bH5,ite_eq_left ⟨h,by omega⟩]
theorem dyM(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.aZS D v).UD k) 339828630))<=3*(339828630+1)*100050*(a.d.wt k)^2:=by
 exact((a.aZS D v).bcV 339828630 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.f3M D v k) _))
theorem iDD(D:kA)(v:Option L) :
 2500000*(6*(a.aZS D v).uf3 339828630)<=3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.dyM D v hj
theorem i0Z(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.aZS D v).UD k=12100):
 2500000*(6*(a.aZS D v).uf3 339828630)+
  (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.aZS D v).UD j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.dyM D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 12100 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem i07(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.aZS D v).UD k=18000):
 2500000*(6*(a.aZS D v).uf3 339828630)+
  (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.aZS D v).UD j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.dyM D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18000 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem i03(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.aZS D (some (x i))).uf3 339828630)+72452129282416162500000<=
  3*(339828630+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.aZS D v).UD k) 339828630))+72452129282416162500000<=
      3*(339828630+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.aZS D (some (x i))).UD [y D i]) 339828630))+_<=_
  rw[a.f3Q hi hw]
  change 40500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-10000)=b-2000:=by change scale (a.d.wt k-10000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6100 339828630 (by decide)
   rw[show (8100:ℕ)-2000=6100 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2000=6101+q by omega]
   have h1:=bEM (6101+q) 339828630
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.aZS D v).UD j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.dyM D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev aO5(v:Option L):KA:=(b.d v).aZS D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def a9H(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.aO5 z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 11338)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem iZt(M:Finset L):
 ug2.aqR 339828630 (b.a9H f h u₀ u₁ M)=
   (∑v∈MA M,(b.aO5 v).uf3 339828630)+
   Z₀.card*Fintype.card (aak 11338 339828630)+
   Df D t*Fintype.card (aak 20000 339828630):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.a9H f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.aO5 x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.a9H f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=11338:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.a9H f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.aO5 x_1.val).UD x_2.val) 339828630))=
   ∑v∈MA M,(b.aO5 v).uf3 339828630:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.aO5 v).uf3 339828630)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.aO5 i.val).UD k) 339828630))
 rw[hL]
include w
theorem i0O(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.aO5 v).uf3 339828630))+
  (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)*(regular D).card+
  (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)*D.n3+
  72452129282416162500000*(ugf D t).card <=
  3*(339828630+1)*100050*b.ac8 M:=by
 let Creg:=3*(339828630+1)*131218262500000+2500000*12099*12100*12101
 let C3:=3*(339828630+1)*190455000000000+2500000*17999*18000*18001
 let C1:ℕ:=72452129282416162500000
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
 change 2500000*(6*(∑v∈MA M,(b.aO5 v).uf3 339828630))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  exact(b.d _).i03 D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).i0Z D (some (x i)) mi mw ((b.d (some (x i))).dDY (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).i07 D (some (x i)) mi mw ((b.d (some (x i))).dDY (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).iDD D v
theorem iZZ(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:cbD (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=cv2 (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.a9H f h u₀ u₁ M)+
  Fintype.card (auO 240 (B.W+339828630*r.natDegree+17180*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply iZ3 a (aGG D)
 dsimp only[cv2]
 rw[b.iZt,zn]
 have sv:=b.i0O w cl kcap
 have htn:=uk8 11338 339828630 (by decide)
 have htj:=uk8 20000 339828630 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 11338 339828630))+D.n0*((11338-1)*11338*(11338+1))=D.n0*(3*11338*(11338+1)*(339828630+1)):=by
  calc 6*(D.n0*Fintype.card (aak 11338 339828630))+D.n0*((11338-1)*11338*(11338+1))
      = D.n0*(6*Fintype.card (aak 11338 339828630)+(11338-1)*11338*(11338+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 339828630))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(339828630+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 339828630))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 339828630)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem i0d
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.a9H f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 12100:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).dDY (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[a9H,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,aO5,mass,(m i hi).1,(m i hi).2]
 rfl
theorem i0p
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.a9H f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 18000:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).dDY (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[a9H,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,aO5,mass,(m i hi).1,(m i hi).2]
 rfl
theorem i0l
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,6100<=k/\∃j,b.a9H f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.aO5 (some (x i))).UD [y D i],by rw[aO5,KA.f3Q _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[a9H,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem i0h(i:I)(hi:i∈Z₀):
 ∃j,b.a9H f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 11338:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem i0t(i:I)(hi:i∈Nq D t):
 ∃j,b.a9H f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def cfb(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.aO5 v).OT i
theorem i0K(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.cfb M i+10000*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 10000 else 0)<=10000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold acw cfb
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.cv6 D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.cv6 D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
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
 rw[KA.points,KA.points,mul_comm 10000,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.bH5 d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.bH5
 by_cases sc:d.af0 i k<;>by_cases goal:KA.cv6 D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def b2I(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.aO5 none).ugd i
 | some v=>(b.aO5 (some v)).ugd i+ukJ T 11338 v+ukJ (Nq D t) 20000 v
theorem i0x(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.b2I T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.aO5 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[b2I,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem iZp(M:Finset L)
 (h:cbD (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=iZ9 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem iZI(T:Finset I)(i:K):
 b.cfb M i+5*(11338*T.card+20000*Df D t)<=
  5*(b.b2I T i none+∑v∈M,b.b2I T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.aO5 v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.aO5 v).ugd i)] at z
 change b.cfb M i<=_ at z
 simp only[b2I,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.aO5 none).ugd i+
   ((∑v∈M,(b.aO5 (some v)).ugd i)+11338*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev bmm(M:Finset L):=cv2 (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem f3U
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.a9H f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.b2I T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.aO5 v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.aO5 v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[b2I,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.f4c _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.aO5 (some (x m))).ugd i=0:=by
    apply KA.f4c
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem i1b(N:aJY L (b.bmm M))(m:N.m=240)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.bmm M)->L}
 (check:aq9 (b.a9H f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.bmm M).W<b.cfb M i+5*(11338*T.card+20000*Df D t+240*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.b2I T i)
  (fun x hx e=>ex x (b.i0x T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.f3U f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.f3U f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.iZI w T i
 rw[m]
 omega
end
section
def dDT(M:Finset L):Prop:=
 cbD (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem i0G(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:crJ D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.dDT M/\5*(b.bmm M).W<b.cfb M i+5*(11338*l+20000*Df D t+240*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine iZV (a:=(S i).natDegree) ps wf (aGG D) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.i0K (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def iEy(q:ℕ):aax:=
 ⟨true,1006,10584616519,130,125,427721,10338371191,(if q=1 then 20920890558 else 36673685104),0,0⟩
theorem iZR{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+762*z0.card+6000*z1.card<=12100*1476421+326995900)
 (k0:∀i∈z0,11338<=v i)(k1:∀i∈z1,6100<=v i)(k2:∀i:I,i∉z0->i∉z1->12100<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6050:ℤ)*((T.card:ℤ)-1476421)<=326995900:=by
 have lb (i:I):12100<=v i+(if i∈z0 then 762 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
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
theorem iHg{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.dDT M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=17180)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*339828630)
 (wt:tG Q wY<=(b.bmm M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,11338<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6100<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->12100<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (iZx ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+762*z0.card+6000*(ugf D t).card<=12100*1476421+326995900:=by
  rw[z0c]
  change tG Q wY<=bnC _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 6050 17180 (q*339828630) 21500000000 326995900
   (iEy q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>iZR (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns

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
def uug81A(F n j r reg n3:ℕ):ℕ:=
 (4768434207*1000000000000+1317426*F+3873982110000000*n+
  14691326260000000*j+196711224000000*r-
  1255490579000000*reg-3741805075000000*n3)/1000000000000
def uAAW81A(F n j r reg n3:ℕ):Box:=⟨1048575,uug81A F n j r reg n3,15188,410000000,by decide⟩
structure RangeH7481A (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:10*reg+21*n3<=21240000
 joint1:j<=n1
 defic:uug81A F n j r reg n3+2250*n+6000*(n1-j)<=10700*1476421+315000000
theorem uBYN81A{F n j r k reg n3 n1:ℕ}(h:RangeH7481A F n j r k reg n3 n1):uug81A F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhw81A(F n j r reg n3:ℕ)(h56:10*reg+21*n3<=21240000):
 let L:=uug81A F n j r reg n3
 1000000000000*L+1255490579000000*reg+3741805075000000*n3 <=
   4768434207*1000000000000+1317426*F+3873982110000000*n+
   14691326260000000*j+196711224000000*r /\
 4768434207*1000000000000+1317426*F+3873982110000000*n+
   14691326260000000*j+196711224000000*r <
   1000000000000*(L+1)+1255490579000000*reg+3741805075000000*n3:=by
 dsimp only
 set S:=4768434207*1000000000000+1317426*F+3873982110000000*n+
   14691326260000000*j+196711224000000*r
 have hs:1255490579000000*reg+3741805075000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-1255490579000000*reg-3741805075000000*n3+1255490579000000*reg+3741805075000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-1255490579000000*reg-3741805075000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-1255490579000000*reg-3741805075000000*n3) (b:=1000000000000) (by decide)
 unfold uug81A
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHW81A{F n j r k reg n3 n1:ℕ}(h:RangeH7481A F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw81A F n j r reg n3 many).2
 omega
theorem uCC981A{F n j r k reg n3 n1 A:ℕ}(h:RangeH7481A F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    142283733849519937500000*(n1-j)+
    (3*(410000000+1)*211021762500000+2500000*10699*10700*10701)*reg+
    (3*(410000000+1)*399836250000000+2500000*15499*15500*15501)*n3 <=
    3*(410000000+1)*100050*F+
    2500000*((3*(410000000+1)*8450*8451-8449*8450*8451)*n+
             (3*(410000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 2444 (uug81A F n j r reg n3+410000000*r+15188*k) 1048575)<
 Fintype.card (Col (uAAW81A F n j r reg n3)):=by
 have c:=a2m (uAAW81A F n j r reg n3)
 simp only[uAAW81A] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=uAhw81A F n j r reg n3 h56
 have auZ:1048575*2444<=uug81A F n j r reg n3+410000000*r+15188*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2444 (uug81A F n j r reg n3+410000000*r+15188*k) 1048575 auZ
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
theorem uBls81A{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:uAZP81A ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)(small81:v<=24100)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+23500*1476421+4000*v <=
    E+10000*(4*db+du+4*dt+q+h)+23500*(l+j))(degree:db<=g+a):
 RangeH7481A F n j db (db+dt+ix) reg v m /\
 5*uug81A F n j db reg v<E+5*(8450*l+20000*j+2444*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:10*reg+21*v<=21240000:=by clear*-shape small81;omega
 obtain⟨hlo,_⟩:=uAhw81A F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug81A F n j db reg v:ℤ)+1255490579000000*reg+3741805075000000*v <=
   4768434207*1000000000000+1317426*F+3873982110000000*n+
   14691326260000000*j+196711224000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uug81A F n j db reg v:ℤ)+2250*n+6000*((m-j:ℕ):ℤ)<=10700*1476421+315000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+23500*1476421+4000*v <=
     E+10000*(4*db+du+4*dt+q+h)+23500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uug81A F n j db reg v:ℤ)<E+5*(8450*l+20000*j+2444*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def uACR81A(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def triple81A (D:kA) : Finset (Option L) :=
 (ME.UM.uko D).image (fun i=>some (x i))
theorem triple81A_iff {i:I}:some (x i)∈triple81A D ↔ D.k i=3:=by
 constructor
 ·intro h
  obtain⟨j,hj,he⟩:=Finset.mem_image.mp h
  have:=aer (Option.some.inj he)
  subst j
  exact(Finset.mem_filter.mp hj).2
 ·intro h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
def reduction81A(D:kA)(v:Option L):ℕ :=17000+(if v∈triple81A D then 5500 else 0)
def u0l81A(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if uACR81A D v k/\10000+reduction81A D v<=a.d.wt k then a.d.wt k-reduction81A D v else a.d.wt k
def urC81A(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,u0l81A a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold u0l81A reduction81A
  split_ifs<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem uA8d81A(D:kA)(v:Option L)(k:List L):
 (a.urC81A D v).d.wt k<=a.d.wt k:=by
 change u0l81A a D v k<=a.d.wt k
 unfold u0l81A
 split<;>omega
theorem uCW681A(D:kA)(v:Option L)(k:List L):
 (a.urC81A D v).UD k<=a.UD k:=by
 have h:=a.uA8d81A D v k
 unfold UD scale
 omega
theorem uBP281A(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.urC81A D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.uCW681A D v k
theorem uAVS81A{i:I}(hi:D.k i=2){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+17000<=t):
 (a.urC81A D (some (x i))).UD [y D i]=scale (t-17000):=by
 have h:uACR81A D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inl hi⟩
 change scale (u0l81A a D (some (x i)) [y D i])=_
 rw[u0l81A,reduction81A,if_neg (show some (x i)∉triple81A D from fun h=>by have h3:=triple81A_iff.mp h;omega),Nat.add_zero,hw,ite_eq_left ⟨h,ht⟩]
theorem uAVT81A{i:I}(hi:D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+(17000+5500)<=t):
 (a.urC81A D (some (x i))).UD [y D i]=scale (t-(17000+5500)):=by
 have h:uACR81A D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inl hi)⟩
 change scale (u0l81A a D (some (x i)) [y D i])=_
 rw[u0l81A,reduction81A,if_pos (triple81A_iff.mpr hi),hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t81A{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.urC81A D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-17000):=by
 have h:uACR81A D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l81A a D (some (x i)) [y D i])=_
 rw[u0l81A,reduction81A,if_neg (show some (x i)∉triple81A D from fun h=>by have h3:=triple81A_iff.mp h;omega),Nat.add_zero,ite_eq_left ⟨h,by omega⟩]
theorem oneH7481A(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.urC81A D v).UD k) 410000000))<=3*(410000000+1)*100050*(a.d.wt k)^2:=by
 exact((a.urC81A D v).bcV 410000000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d81A D v k) _))
theorem allH7481A(D:kA)(v:Option L) :
 2500000*(6*(a.urC81A D v).uf3 410000000)<=3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7481A D v hj
theorem uDP381A(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.urC81A D v).UD k=10700):
 2500000*(6*(a.urC81A D v).uf3 410000000)+
  (3*(410000000+1)*211021762500000+2500000*10699*10700*10701)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81A D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481A D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 10700 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB81A(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.urC81A D v).UD k=15500):
 2500000*(6*(a.urC81A D v).uf3 410000000)+
  (3*(410000000+1)*399836250000000+2500000*15499*15500*15501)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81A D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481A D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 15500 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPv81A(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:42500<=a.d.wt [y D i]):
 2500000*(6*(a.urC81A D (some (x i))).uf3 410000000)+142283733849519937500000<=
  3*(410000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.urC81A D v).UD k) 410000000))+142283733849519937500000<=
      3*(410000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.urC81A D (some (x i))).UD [y D i]) 410000000))+_<=_
  rw[a.uA8t81A hi (by omega)]
  change 42500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-17000)=b-3400:=by change scale (a.d.wt k-17000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8500
  ·rw[heq]
   have ht:=uk8 5100 410000000 (by decide)
   rw[show (8500:ℕ)-3400=5100 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8501<=b by omega)
   rw[hq,show 8501+q-3400=5101+q by omega]
   have h1:=bEM (5101+q) 410000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81A D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7481A D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev dH7481A(v:Option L):KA:=(b.d v).urC81A D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def us581A(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.dH7481A z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 8450)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY81A(M:Finset L):
 ug2.aqR 410000000 (b.us581A f h u₀ u₁ M)=
   (∑v∈MA M,(b.dH7481A v).uf3 410000000)+
   Z₀.card*Fintype.card (aak 8450 410000000)+
   Df D t*Fintype.card (aak 20000 410000000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.us581A f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7481A x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us581A f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=8450:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.us581A f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.dH7481A x_1.val).UD x_2.val) 410000000))=
   ∑v∈MA M,(b.dH7481A v).uf3 410000000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.dH7481A v).uf3 410000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.dH7481A i.val).UD k) 410000000))
 rw[hL]
include w
theorem uDJ881A(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.dH7481A v).uf3 410000000))+
  (3*(410000000+1)*211021762500000+2500000*10699*10700*10701)*(regular D).card+
  (3*(410000000+1)*399836250000000+2500000*15499*15500*15501)*D.n3+
  142283733849519937500000*(ugf D t).card <=
  3*(410000000+1)*100050*b.ac8 M:=by
 let Creg:=3*(410000000+1)*211021762500000+2500000*10699*10700*10701
 let C3:=3*(410000000+1)*399836250000000+2500000*15499*15500*15501
 let C1:ℕ:=142283733849519937500000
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
 change 2500000*(6*(∑v∈MA M,(b.dH7481A v).uf3 410000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  obtain⟨hk,HW,_⟩:=(b.mark13Raw i ht).2 hi1
  have hw:42500<=(b.d (some (x i))).d.wt [y D i]:=by split at HW<;>omega
  exact(b.d _).uDPv81A D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).uDP381A D (some (x i)) mi mw ((b.d (some (x i))).uAVS81A (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).uDQB81A D (some (x i)) mi mw ((b.d (some (x i))).uAVT81A (D:=D) (i:=i) hk3 mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).allH7481A D v
theorem uC9J81A(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:RangeH7481A (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW81A (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.us581A f h u₀ u₁ M)+
  Fintype.card (auO 2444 (B.W+410000000*r.natDegree+15188*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC981A a (aGG D)
 dsimp only[uAAW81A]
 rw[b.uBVY81A,zn]
 have sv:=b.uDJ881A w cl kcap
 have htn:=uk8 8450 410000000 (by decide)
 have htj:=uk8 20000 410000000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 8450 410000000))+D.n0*((8450-1)*8450*(8450+1))=D.n0*(3*8450*(8450+1)*(410000000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 8450 410000000))+D.n0*((8450-1)*8450*(8450+1))
      = D.n0*(6*Fintype.card (aak 8450 410000000)+(8450-1)*8450*(8450+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(410000000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 410000000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO581A
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.us581A f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 10700:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS81A (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581A,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481A,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx81A
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us581A f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 15500:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVT81A (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581A,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481A,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp81A
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,4700<=k/\∃j,b.us581A f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.dH7481A (some (x i))).UD [y D i],by rw[dH7481A,KA.uA8t81A _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us581A,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh81A(i:I)(hi:i∈Z₀):
 ∃j,b.us581A f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 8450:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD81A(i:I)(hi:i∈Nq D t):
 ∃j,b.us581A f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g81A(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.dH7481A v).OT i
theorem uDHs81A(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.u8g81A M i+17000*good D P S t i Z₀+5500*D.n3:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 17000 else 0)<=17000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 have sub3:∑v∈MA M,(if v∈KA.triple81A D then 5500 else 0)<=5500*D.n3:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  apply Nat.mul_le_mul_left
  refine (Finset.card_le_card (show _⊆KA.triple81A D from fun j hj=>(Finset.mem_filter.mp hj).2)).trans ?_
  refine Finset.card_image_le.trans ?_
  unfold uko kA.n3
  apply Finset.card_le_card
  intro j hj
  have h:=(Finset.mem_filter.mp hj).2
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  omega
 rw[Nat.add_assoc]
 refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add sub sub3) _)
 rw[<-Finset.sum_add_distrib]
 unfold acw u8g81A
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.uACR81A D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.uACR81A D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
 have lim:KA.reduction81A D v*Uv.card<=(if v∈V then 17000 else 0)+(if v∈KA.triple81A D then 5500 else 0):=by
  unfold KA.reduction81A
  by_cases nh:v∈V
  ·rw[if_pos nh]
   exact (Nat.mul_le_mul_left _ count).trans (le_of_eq (Nat.mul_one _))
  ·rw[if_neg nh]
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[KA.points,KA.points,mul_comm (KA.reduction81A D v),<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.u0l81A d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.u0l81A
 by_cases sc:d.af0 i k<;>by_cases goal:KA.uACR81A D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5k81A(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.dH7481A none).ugd i
 | some v=>(b.dH7481A (some v)).ugd i+ukJ T 8450 v+ukJ (Nq D t) 20000 v
theorem uCTO81A(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.u5k81A T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7481A (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k81A,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem uBTF81A(M:Finset L)
 (h:RangeH7481A (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=uCHW81A h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjI81A(T:Finset I)(i:K):
 b.u8g81A M i+5*(8450*T.card+20000*Df D t)<=
  5*(b.u5k81A T i none+∑v∈M,b.u5k81A T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.dH7481A v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.dH7481A v).ugd i)] at z
 change b.u8g81A M i<=_ at z
 simp only[u5k81A,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.dH7481A none).ugd i+
   ((∑v∈M,(b.dH7481A (some v)).ugd i)+8450*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev boxH7481A(M:Finset L):=uAAW81A (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem uBAg81A
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.us581A f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.u5k81A T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7481A v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.dH7481A v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k81A,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.uBP281A _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7481A (some (x m))).ugd i=0:=by
    apply KA.uBP281A
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP81A(N:aJY L (b.boxH7481A M))(m:N.m=2444)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7481A M)->L}
 (check:aq9 (b.us581A f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7481A M).W<b.u8g81A M i+5*(8450*T.card+20000*Df D t+2444*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.u5k81A T i)
  (fun x hx e=>ex x (b.uCTO81A T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg81A f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg81A f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI81A w T i
 rw[m]
 omega
end
section
def uARL81A(M:Finset L):Prop:=
 RangeH7481A (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf81A(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:AccountH7481A D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.uARL81A M/\5*(b.boxH7481A M).W<b.u8g81A M i+5*(8450*l+20000*Df D t+2444*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls81A (a:=(S i).natDegree) ps wf (aGG D) (by have z:D.n0+D.n1+D.n3<=24100:=(by exact_mod_cast pay.base.2.1);omega) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.uDHs81A (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def capH7481A(q:ℕ):aax:=
 ⟨true,969,10666667810,129,129,427717,9959774840,(if q=1 then 20624345498 else 36269893160),0,0⟩
theorem uBkc81A{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+2250*z0.card+6000*z1.card<=10700*1476421+315000000)
 (k0:∀i∈z0,8450<=v i)(k1:∀i∈z1,4700<=v i)(k2:∀i:I,i∉z0->i∉z1->10700<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5350:ℤ)*((T.card:ℤ)-1476421)<=315000000:=by
 have lb (i:I):10700<=v i+(if i∈z0 then 2250 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2250 else 0)<=2250*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2250 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem payH7481A{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.uARL81A M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=15188)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*410000000)
 (wt:tG Q wY<=(b.boxH7481A M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,8450<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,4700<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->10700<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (uBYN81A ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+2250*z0.card+6000*(ugf D t).card<=10700*1476421+315000000:=by
  rw[z0c]
  change tG Q wY<=uug81A _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 5350 15188 (q*410000000) 21500000000 315000000
   (capH7481A q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>uBkc81A (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns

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
def uug81B(F n j r reg n3:ℕ):ℕ:=
 (4419459239*1000000000000+1342347*F+4336288216000000*n+
  15036326253000000*j+59644952000000*r-
  1354372623000000*reg-3952118140000000*n3)/1000000000000
def uAAW81B(F n j r reg n3:ℕ):Box:=⟨1048575,uug81B F n j r reg n3,14906,410000000,by decide⟩
structure RangeH7481B (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:10*reg+21*n3<=21240000
 joint1:j<=n1
 defic:uug81B F n j r reg n3+1500*n+6000*(n1-j)<=10500*1476421+315000000
theorem uBYN81B{F n j r k reg n3 n1:ℕ}(h:RangeH7481B F n j r k reg n3 n1):uug81B F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhw81B(F n j r reg n3:ℕ)(h56:10*reg+21*n3<=21240000):
 let L:=uug81B F n j r reg n3
 1000000000000*L+1354372623000000*reg+3952118140000000*n3 <=
   4419459239*1000000000000+1342347*F+4336288216000000*n+
   15036326253000000*j+59644952000000*r /\
 4419459239*1000000000000+1342347*F+4336288216000000*n+
   15036326253000000*j+59644952000000*r <
   1000000000000*(L+1)+1354372623000000*reg+3952118140000000*n3:=by
 dsimp only
 set S:=4419459239*1000000000000+1342347*F+4336288216000000*n+
   15036326253000000*j+59644952000000*r
 have hs:1354372623000000*reg+3952118140000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-1354372623000000*reg-3952118140000000*n3+1354372623000000*reg+3952118140000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-1354372623000000*reg-3952118140000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-1354372623000000*reg-3952118140000000*n3) (b:=1000000000000) (by decide)
 unfold uug81B
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHW81B{F n j r k reg n3 n1:ℕ}(h:RangeH7481B F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw81B F n j r reg n3 many).2
 omega
theorem uCC981B{F n j r k reg n3 n1 A:ℕ}(h:RangeH7481B F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    148434311359521937500000*(n1-j)+
    (3*(410000000+1)*221622262500000+2500000*10499*10500*10501)*reg+
    (3*(410000000+1)*415236750000000+2500000*15299*15300*15301)*n3 <=
    3*(410000000+1)*100050*F+
    2500000*((3*(410000000+1)*9000*9001-8999*9000*9001)*n+
             (3*(410000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 1333 (uug81B F n j r reg n3+410000000*r+14906*k) 1048575)<
 Fintype.card (Col (uAAW81B F n j r reg n3)):=by
 have c:=a2m (uAAW81B F n j r reg n3)
 simp only[uAAW81B] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=uAhw81B F n j r reg n3 h56
 have auZ:1048575*1333<=uug81B F n j r reg n3+410000000*r+14906*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 1333 (uug81B F n j r reg n3+410000000*r+14906*k) 1048575 auZ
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
theorem uBls81B{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:uAZP81B ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)(small81:v<=24100)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+22500*1476421+4000*v <=
    E+10000*(4*db+du+4*dt+q+h)+22500*(l+j))(degree:db<=g+a):
 RangeH7481B F n j db (db+dt+ix) reg v m /\
 5*uug81B F n j db reg v<E+5*(9000*l+20000*j+1333*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:10*reg+21*v<=21240000:=by clear*-shape small81;omega
 obtain⟨hlo,_⟩:=uAhw81B F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug81B F n j db reg v:ℤ)+1354372623000000*reg+3952118140000000*v <=
   4419459239*1000000000000+1342347*F+4336288216000000*n+
   15036326253000000*j+59644952000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uug81B F n j db reg v:ℤ)+1500*n+6000*((m-j:ℕ):ℤ)<=10500*1476421+315000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+22500*1476421+4000*v <=
     E+10000*(4*db+du+4*dt+q+h)+22500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uug81B F n j db reg v:ℤ)<E+5*(9000*l+20000*j+1333*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def uACR81B(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def triple81B (D:kA) : Finset (Option L) :=
 (ME.UM.uko D).image (fun i=>some (x i))
theorem triple81B_iff {i:I}:some (x i)∈triple81B D ↔ D.k i=3:=by
 constructor
 ·intro h
  obtain⟨j,hj,he⟩:=Finset.mem_image.mp h
  have:=aer (Option.some.inj he)
  subst j
  exact(Finset.mem_filter.mp hj).2
 ·intro h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
def reduction81B(D:kA)(v:Option L):ℕ :=18000+(if v∈triple81B D then 5500 else 0)
def u0l81B(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if uACR81B D v k/\10000+reduction81B D v<=a.d.wt k then a.d.wt k-reduction81B D v else a.d.wt k
def urC81B(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,u0l81B a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold u0l81B reduction81B
  split_ifs<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem uA8d81B(D:kA)(v:Option L)(k:List L):
 (a.urC81B D v).d.wt k<=a.d.wt k:=by
 change u0l81B a D v k<=a.d.wt k
 unfold u0l81B
 split<;>omega
theorem uCW681B(D:kA)(v:Option L)(k:List L):
 (a.urC81B D v).UD k<=a.UD k:=by
 have h:=a.uA8d81B D v k
 unfold UD scale
 omega
theorem uBP281B(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.urC81B D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.uCW681B D v k
theorem uAVS81B{i:I}(hi:D.k i=2){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+18000<=t):
 (a.urC81B D (some (x i))).UD [y D i]=scale (t-18000):=by
 have h:uACR81B D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inl hi⟩
 change scale (u0l81B a D (some (x i)) [y D i])=_
 rw[u0l81B,reduction81B,if_neg (show some (x i)∉triple81B D from fun h=>by have h3:=triple81B_iff.mp h;omega),Nat.add_zero,hw,ite_eq_left ⟨h,ht⟩]
theorem uAVT81B{i:I}(hi:D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+(18000+5500)<=t):
 (a.urC81B D (some (x i))).UD [y D i]=scale (t-(18000+5500)):=by
 have h:uACR81B D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inl hi)⟩
 change scale (u0l81B a D (some (x i)) [y D i])=_
 rw[u0l81B,reduction81B,if_pos (triple81B_iff.mpr hi),hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t81B{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.urC81B D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-18000):=by
 have h:uACR81B D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l81B a D (some (x i)) [y D i])=_
 rw[u0l81B,reduction81B,if_neg (show some (x i)∉triple81B D from fun h=>by have h3:=triple81B_iff.mp h;omega),Nat.add_zero,ite_eq_left ⟨h,by omega⟩]
theorem oneH7481B(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.urC81B D v).UD k) 410000000))<=3*(410000000+1)*100050*(a.d.wt k)^2:=by
 exact((a.urC81B D v).bcV 410000000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d81B D v k) _))
theorem allH7481B(D:kA)(v:Option L) :
 2500000*(6*(a.urC81B D v).uf3 410000000)<=3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7481B D v hj
theorem uDP381B(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.urC81B D v).UD k=10500):
 2500000*(6*(a.urC81B D v).uf3 410000000)+
  (3*(410000000+1)*221622262500000+2500000*10499*10500*10501)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81B D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481B D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 10500 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB81B(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.urC81B D v).UD k=15300):
 2500000*(6*(a.urC81B D v).uf3 410000000)+
  (3*(410000000+1)*415236750000000+2500000*15299*15300*15301)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81B D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481B D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 15300 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPv81B(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:42500<=a.d.wt [y D i]):
 2500000*(6*(a.urC81B D (some (x i))).uf3 410000000)+148434311359521937500000<=
  3*(410000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.urC81B D v).UD k) 410000000))+148434311359521937500000<=
      3*(410000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.urC81B D (some (x i))).UD [y D i]) 410000000))+_<=_
  rw[a.uA8t81B hi (by omega)]
  change 42500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-18000)=b-3600:=by change scale (a.d.wt k-18000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8500
  ·rw[heq]
   have ht:=uk8 4900 410000000 (by decide)
   rw[show (8500:ℕ)-3600=4900 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8501<=b by omega)
   rw[hq,show 8501+q-3600=4901+q by omega]
   have h1:=bEM (4901+q) 410000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81B D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7481B D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev dH7481B(v:Option L):KA:=(b.d v).urC81B D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def us581B(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.dH7481B z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 9000)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY81B(M:Finset L):
 ug2.aqR 410000000 (b.us581B f h u₀ u₁ M)=
   (∑v∈MA M,(b.dH7481B v).uf3 410000000)+
   Z₀.card*Fintype.card (aak 9000 410000000)+
   Df D t*Fintype.card (aak 20000 410000000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.us581B f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7481B x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us581B f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=9000:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.us581B f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.dH7481B x_1.val).UD x_2.val) 410000000))=
   ∑v∈MA M,(b.dH7481B v).uf3 410000000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.dH7481B v).uf3 410000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.dH7481B i.val).UD k) 410000000))
 rw[hL]
include w
theorem uDJ881B(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.dH7481B v).uf3 410000000))+
  (3*(410000000+1)*221622262500000+2500000*10499*10500*10501)*(regular D).card+
  (3*(410000000+1)*415236750000000+2500000*15299*15300*15301)*D.n3+
  148434311359521937500000*(ugf D t).card <=
  3*(410000000+1)*100050*b.ac8 M:=by
 let Creg:=3*(410000000+1)*221622262500000+2500000*10499*10500*10501
 let C3:=3*(410000000+1)*415236750000000+2500000*15299*15300*15301
 let C1:ℕ:=148434311359521937500000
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
 change 2500000*(6*(∑v∈MA M,(b.dH7481B v).uf3 410000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  obtain⟨hk,HW,_⟩:=(b.mark13Raw i ht).2 hi1
  have hw:42500<=(b.d (some (x i))).d.wt [y D i]:=by split at HW<;>omega
  exact(b.d _).uDPv81B D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).uDP381B D (some (x i)) mi mw ((b.d (some (x i))).uAVS81B (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).uDQB81B D (some (x i)) mi mw ((b.d (some (x i))).uAVT81B (D:=D) (i:=i) hk3 mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).allH7481B D v
theorem uC9J81B(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:RangeH7481B (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW81B (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.us581B f h u₀ u₁ M)+
  Fintype.card (auO 1333 (B.W+410000000*r.natDegree+14906*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC981B a (aGG D)
 dsimp only[uAAW81B]
 rw[b.uBVY81B,zn]
 have sv:=b.uDJ881B w cl kcap
 have htn:=uk8 9000 410000000 (by decide)
 have htj:=uk8 20000 410000000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 9000 410000000))+D.n0*((9000-1)*9000*(9000+1))=D.n0*(3*9000*(9000+1)*(410000000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 9000 410000000))+D.n0*((9000-1)*9000*(9000+1))
      = D.n0*(6*Fintype.card (aak 9000 410000000)+(9000-1)*9000*(9000+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(410000000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 410000000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO581B
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.us581B f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 10500:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS81B (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581B,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481B,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx81B
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us581B f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 15300:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVT81B (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581B,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481B,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp81B
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,4500<=k/\∃j,b.us581B f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.dH7481B (some (x i))).UD [y D i],by rw[dH7481B,KA.uA8t81B _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us581B,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh81B(i:I)(hi:i∈Z₀):
 ∃j,b.us581B f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 9000:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD81B(i:I)(hi:i∈Nq D t):
 ∃j,b.us581B f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g81B(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.dH7481B v).OT i
theorem uDHs81B(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.u8g81B M i+18000*good D P S t i Z₀+5500*D.n3:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 18000 else 0)<=18000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 have sub3:∑v∈MA M,(if v∈KA.triple81B D then 5500 else 0)<=5500*D.n3:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  apply Nat.mul_le_mul_left
  refine (Finset.card_le_card (show _⊆KA.triple81B D from fun j hj=>(Finset.mem_filter.mp hj).2)).trans ?_
  refine Finset.card_image_le.trans ?_
  unfold uko kA.n3
  apply Finset.card_le_card
  intro j hj
  have h:=(Finset.mem_filter.mp hj).2
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  omega
 rw[Nat.add_assoc]
 refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add sub sub3) _)
 rw[<-Finset.sum_add_distrib]
 unfold acw u8g81B
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.uACR81B D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.uACR81B D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
 have lim:KA.reduction81B D v*Uv.card<=(if v∈V then 18000 else 0)+(if v∈KA.triple81B D then 5500 else 0):=by
  unfold KA.reduction81B
  by_cases nh:v∈V
  ·rw[if_pos nh]
   exact (Nat.mul_le_mul_left _ count).trans (le_of_eq (Nat.mul_one _))
  ·rw[if_neg nh]
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[KA.points,KA.points,mul_comm (KA.reduction81B D v),<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.u0l81B d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.u0l81B
 by_cases sc:d.af0 i k<;>by_cases goal:KA.uACR81B D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5k81B(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.dH7481B none).ugd i
 | some v=>(b.dH7481B (some v)).ugd i+ukJ T 9000 v+ukJ (Nq D t) 20000 v
theorem uCTO81B(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.u5k81B T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7481B (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k81B,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem uBTF81B(M:Finset L)
 (h:RangeH7481B (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=uCHW81B h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjI81B(T:Finset I)(i:K):
 b.u8g81B M i+5*(9000*T.card+20000*Df D t)<=
  5*(b.u5k81B T i none+∑v∈M,b.u5k81B T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.dH7481B v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.dH7481B v).ugd i)] at z
 change b.u8g81B M i<=_ at z
 simp only[u5k81B,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.dH7481B none).ugd i+
   ((∑v∈M,(b.dH7481B (some v)).ugd i)+9000*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev boxH7481B(M:Finset L):=uAAW81B (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem uBAg81B
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.us581B f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.u5k81B T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7481B v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.dH7481B v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k81B,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.uBP281B _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7481B (some (x m))).ugd i=0:=by
    apply KA.uBP281B
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP81B(N:aJY L (b.boxH7481B M))(m:N.m=1333)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7481B M)->L}
 (check:aq9 (b.us581B f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7481B M).W<b.u8g81B M i+5*(9000*T.card+20000*Df D t+1333*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.u5k81B T i)
  (fun x hx e=>ex x (b.uCTO81B T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg81B f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg81B f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI81B w T i
 rw[m]
 omega
end
section
def uARL81B(M:Finset L):Prop:=
 RangeH7481B (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf81B(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:AccountH7481B D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.uARL81B M/\5*(b.boxH7481B M).W<b.u8g81B M i+5*(9000*l+20000*Df D t+1333*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls81B (a:=(S i).natDegree) ps wf (aGG D) (by have z:D.n0+D.n1+D.n3<=24100:=(by exact_mod_cast pay.base.2.1);omega) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.uDHs81B (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def capH7481B(q:ℕ):aax:=
 ⟨true,969,11371902046,121,128,427718,9959751559,(if q=1 then 21329556453 else 37680326711),0,0⟩
theorem uBkc81B{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+1500*z0.card+6000*z1.card<=10500*1476421+315000000)
 (k0:∀i∈z0,9000<=v i)(k1:∀i∈z1,4500<=v i)(k2:∀i:I,i∉z0->i∉z1->10500<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5250:ℤ)*((T.card:ℤ)-1476421)<=315000000:=by
 have lb (i:I):10500<=v i+(if i∈z0 then 1500 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 1500 else 0)<=1500*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 1500 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem payH7481B{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.uARL81B M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=14906)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*410000000)
 (wt:tG Q wY<=(b.boxH7481B M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,9000<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,4500<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->10500<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (uBYN81B ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+1500*z0.card+6000*(ugf D t).card<=10500*1476421+315000000:=by
  rw[z0c]
  change tG Q wY<=uug81B _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 5250 14906 (q*410000000) 21500000000 315000000
   (capH7481B q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>uBkc81B (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns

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
def uug81C(F n j r reg n3:ℕ):ℕ:=
 (6823587287*1000000000000+1185593*F+3583401821000000*n+
  12815874978000000*j+234671690000000*r-
  731703082000000*reg-1503668402000000*n3)/1000000000000
def uAAW81C(F n j r reg n3:ℕ):Box:=⟨1048575,uug81C F n j r reg n3,16877,410000000,by decide⟩
structure RangeH7481C (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:10*reg+21*n3<=21240000
 joint1:j<=n1
 defic:uug81C F n j r reg n3+2500*n+6000*(n1-j)<=11900*1476421+315000000
theorem uBYN81C{F n j r k reg n3 n1:ℕ}(h:RangeH7481C F n j r k reg n3 n1):uug81C F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhw81C(F n j r reg n3:ℕ)(h56:10*reg+21*n3<=21240000):
 let L:=uug81C F n j r reg n3
 1000000000000*L+731703082000000*reg+1503668402000000*n3 <=
   6823587287*1000000000000+1185593*F+3583401821000000*n+
   12815874978000000*j+234671690000000*r /\
 6823587287*1000000000000+1185593*F+3583401821000000*n+
   12815874978000000*j+234671690000000*r <
   1000000000000*(L+1)+731703082000000*reg+1503668402000000*n3:=by
 dsimp only
 set S:=6823587287*1000000000000+1185593*F+3583401821000000*n+
   12815874978000000*j+234671690000000*r
 have hs:731703082000000*reg+1503668402000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-731703082000000*reg-1503668402000000*n3+731703082000000*reg+1503668402000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-731703082000000*reg-1503668402000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-731703082000000*reg-1503668402000000*n3) (b:=1000000000000) (by decide)
 unfold uug81C
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHW81C{F n j r k reg n3 n1:ℕ}(h:RangeH7481C F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw81C F n j r reg n3 many).2
 omega
theorem uCC981C{F n j r k reg n3 n1 A:ℕ}(h:RangeH7481C F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    100214337236907937500000*(n1-j)+
    (3*(410000000+1)*143218762500000+2500000*11899*11900*11901)*reg+
    (3*(410000000+1)*208355500000000+2500000*17799*17800*17801)*n3 <=
    3*(410000000+1)*100050*F+
    2500000*((3*(410000000+1)*9400*9401-9399*9400*9401)*n+
             (3*(410000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 2814 (uug81C F n j r reg n3+410000000*r+16877*k) 1048575)<
 Fintype.card (Col (uAAW81C F n j r reg n3)):=by
 have c:=a2m (uAAW81C F n j r reg n3)
 simp only[uAAW81C] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=uAhw81C F n j r reg n3 h56
 have auZ:1048575*2814<=uug81C F n j r reg n3+410000000*r+16877*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2814 (uug81C F n j r reg n3+410000000*r+16877*k) 1048575 auZ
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
theorem uBls81C{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:uAZP81C ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)(small81:v<=24100)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+29500*1476421+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+29500*(l+j))(degree:db<=g+a):
 RangeH7481C F n j db (db+dt+ix) reg v m /\
 5*uug81C F n j db reg v<E+5*(9400*l+20000*j+2814*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:10*reg+21*v<=21240000:=by clear*-shape small81;omega
 obtain⟨hlo,_⟩:=uAhw81C F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug81C F n j db reg v:ℤ)+731703082000000*reg+1503668402000000*v <=
   6823587287*1000000000000+1185593*F+3583401821000000*n+
   12815874978000000*j+234671690000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uug81C F n j db reg v:ℤ)+2500*n+6000*((m-j:ℕ):ℤ)<=11900*1476421+315000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+29500*1476421+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+29500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uug81C F n j db reg v:ℤ)<E+5*(9400*l+20000*j+2814*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def uACR81C(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def triple81C (D:kA) : Finset (Option L) :=
 (ME.UM.uko D).image (fun i=>some (x i))
theorem triple81C_iff {i:I}:some (x i)∈triple81C D ↔ D.k i=3:=by
 constructor
 ·intro h
  obtain⟨j,hj,he⟩:=Finset.mem_image.mp h
  have:=aer (Option.some.inj he)
  subst j
  exact(Finset.mem_filter.mp hj).2
 ·intro h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
def reduction81C(D:kA)(v:Option L):ℕ :=11000+(if v∈triple81C D then 0 else 0)
def u0l81C(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if uACR81C D v k/\10000+reduction81C D v<=a.d.wt k then a.d.wt k-reduction81C D v else a.d.wt k
def urC81C(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,u0l81C a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold u0l81C reduction81C
  split_ifs<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem uA8d81C(D:kA)(v:Option L)(k:List L):
 (a.urC81C D v).d.wt k<=a.d.wt k:=by
 change u0l81C a D v k<=a.d.wt k
 unfold u0l81C
 split<;>omega
theorem uCW681C(D:kA)(v:Option L)(k:List L):
 (a.urC81C D v).UD k<=a.UD k:=by
 have h:=a.uA8d81C D v k
 unfold UD scale
 omega
theorem uBP281C(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.urC81C D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.uCW681C D v k
theorem uAVS81C{i:I}(hi:D.k i=2){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+11000<=t):
 (a.urC81C D (some (x i))).UD [y D i]=scale (t-11000):=by
 have h:uACR81C D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inl hi⟩
 change scale (u0l81C a D (some (x i)) [y D i])=_
 rw[u0l81C,reduction81C,if_neg (show some (x i)∉triple81C D from fun h=>by have h3:=triple81C_iff.mp h;omega),Nat.add_zero,hw,ite_eq_left ⟨h,ht⟩]
theorem uAVT81C{i:I}(hi:D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+(11000+0)<=t):
 (a.urC81C D (some (x i))).UD [y D i]=scale (t-(11000+0)):=by
 have h:uACR81C D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inl hi)⟩
 change scale (u0l81C a D (some (x i)) [y D i])=_
 rw[u0l81C,reduction81C,if_pos (triple81C_iff.mpr hi),hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t81C{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.urC81C D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-11000):=by
 have h:uACR81C D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l81C a D (some (x i)) [y D i])=_
 rw[u0l81C,reduction81C,if_neg (show some (x i)∉triple81C D from fun h=>by have h3:=triple81C_iff.mp h;omega),Nat.add_zero,ite_eq_left ⟨h,by omega⟩]
theorem oneH7481C(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.urC81C D v).UD k) 410000000))<=3*(410000000+1)*100050*(a.d.wt k)^2:=by
 exact((a.urC81C D v).bcV 410000000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d81C D v k) _))
theorem allH7481C(D:kA)(v:Option L) :
 2500000*(6*(a.urC81C D v).uf3 410000000)<=3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7481C D v hj
theorem uDP381C(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.urC81C D v).UD k=11900):
 2500000*(6*(a.urC81C D v).uf3 410000000)+
  (3*(410000000+1)*143218762500000+2500000*11899*11900*11901)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81C D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481C D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 11900 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB81C(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.urC81C D v).UD k=17800):
 2500000*(6*(a.urC81C D v).uf3 410000000)+
  (3*(410000000+1)*208355500000000+2500000*17799*17800*17801)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81C D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481C D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 17800 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPv81C(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:42500<=a.d.wt [y D i]):
 2500000*(6*(a.urC81C D (some (x i))).uf3 410000000)+100214337236907937500000<=
  3*(410000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.urC81C D v).UD k) 410000000))+100214337236907937500000<=
      3*(410000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.urC81C D (some (x i))).UD [y D i]) 410000000))+_<=_
  rw[a.uA8t81C hi (by omega)]
  change 42500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-11000)=b-2200:=by change scale (a.d.wt k-11000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8500
  ·rw[heq]
   have ht:=uk8 6300 410000000 (by decide)
   rw[show (8500:ℕ)-2200=6300 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8501<=b by omega)
   rw[hq,show 8501+q-2200=6301+q by omega]
   have h1:=bEM (6301+q) 410000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81C D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7481C D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev dH7481C(v:Option L):KA:=(b.d v).urC81C D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def us581C(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.dH7481C z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 9400)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY81C(M:Finset L):
 ug2.aqR 410000000 (b.us581C f h u₀ u₁ M)=
   (∑v∈MA M,(b.dH7481C v).uf3 410000000)+
   Z₀.card*Fintype.card (aak 9400 410000000)+
   Df D t*Fintype.card (aak 20000 410000000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.us581C f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7481C x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us581C f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=9400:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.us581C f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.dH7481C x_1.val).UD x_2.val) 410000000))=
   ∑v∈MA M,(b.dH7481C v).uf3 410000000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.dH7481C v).uf3 410000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.dH7481C i.val).UD k) 410000000))
 rw[hL]
include w
theorem uDJ881C(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.dH7481C v).uf3 410000000))+
  (3*(410000000+1)*143218762500000+2500000*11899*11900*11901)*(regular D).card+
  (3*(410000000+1)*208355500000000+2500000*17799*17800*17801)*D.n3+
  100214337236907937500000*(ugf D t).card <=
  3*(410000000+1)*100050*b.ac8 M:=by
 let Creg:=3*(410000000+1)*143218762500000+2500000*11899*11900*11901
 let C3:=3*(410000000+1)*208355500000000+2500000*17799*17800*17801
 let C1:ℕ:=100214337236907937500000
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
 change 2500000*(6*(∑v∈MA M,(b.dH7481C v).uf3 410000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  obtain⟨hk,HW,_⟩:=(b.mark13Raw i ht).2 hi1
  have hw:42500<=(b.d (some (x i))).d.wt [y D i]:=by split at HW<;>omega
  exact(b.d _).uDPv81C D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).uDP381C D (some (x i)) mi mw ((b.d (some (x i))).uAVS81C (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).uDQB81C D (some (x i)) mi mw ((b.d (some (x i))).uAVT81C (D:=D) (i:=i) hk3 mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).allH7481C D v
theorem uC9J81C(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:RangeH7481C (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW81C (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.us581C f h u₀ u₁ M)+
  Fintype.card (auO 2814 (B.W+410000000*r.natDegree+16877*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC981C a (aGG D)
 dsimp only[uAAW81C]
 rw[b.uBVY81C,zn]
 have sv:=b.uDJ881C w cl kcap
 have htn:=uk8 9400 410000000 (by decide)
 have htj:=uk8 20000 410000000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 9400 410000000))+D.n0*((9400-1)*9400*(9400+1))=D.n0*(3*9400*(9400+1)*(410000000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 9400 410000000))+D.n0*((9400-1)*9400*(9400+1))
      = D.n0*(6*Fintype.card (aak 9400 410000000)+(9400-1)*9400*(9400+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(410000000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 410000000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO581C
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.us581C f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 11900:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS81C (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581C,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481C,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx81C
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us581C f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 17800:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVT81C (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581C,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481C,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp81C
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,5900<=k/\∃j,b.us581C f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.dH7481C (some (x i))).UD [y D i],by rw[dH7481C,KA.uA8t81C _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us581C,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh81C(i:I)(hi:i∈Z₀):
 ∃j,b.us581C f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 9400:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD81C(i:I)(hi:i∈Nq D t):
 ∃j,b.us581C f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g81C(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.dH7481C v).OT i
theorem uDHs81C(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.u8g81C M i+11000*good D P S t i Z₀+0*D.n3:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 11000 else 0)<=11000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 have sub3:∑v∈MA M,(if v∈KA.triple81C D then 0 else 0)<=0*D.n3:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  apply Nat.mul_le_mul_left
  refine (Finset.card_le_card (show _⊆KA.triple81C D from fun j hj=>(Finset.mem_filter.mp hj).2)).trans ?_
  refine Finset.card_image_le.trans ?_
  unfold uko kA.n3
  apply Finset.card_le_card
  intro j hj
  have h:=(Finset.mem_filter.mp hj).2
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  omega
 rw[Nat.add_assoc]
 refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add sub sub3) _)
 rw[<-Finset.sum_add_distrib]
 unfold acw u8g81C
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.uACR81C D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.uACR81C D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
 have lim:KA.reduction81C D v*Uv.card<=(if v∈V then 11000 else 0)+(if v∈KA.triple81C D then 0 else 0):=by
  unfold KA.reduction81C
  by_cases nh:v∈V
  ·rw[if_pos nh]
   exact (Nat.mul_le_mul_left _ count).trans (le_of_eq (Nat.mul_one _))
  ·rw[if_neg nh]
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[KA.points,KA.points,mul_comm (KA.reduction81C D v),<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.u0l81C d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.u0l81C
 by_cases sc:d.af0 i k<;>by_cases goal:KA.uACR81C D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5k81C(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.dH7481C none).ugd i
 | some v=>(b.dH7481C (some v)).ugd i+ukJ T 9400 v+ukJ (Nq D t) 20000 v
theorem uCTO81C(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.u5k81C T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7481C (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k81C,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem uBTF81C(M:Finset L)
 (h:RangeH7481C (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=uCHW81C h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjI81C(T:Finset I)(i:K):
 b.u8g81C M i+5*(9400*T.card+20000*Df D t)<=
  5*(b.u5k81C T i none+∑v∈M,b.u5k81C T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.dH7481C v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.dH7481C v).ugd i)] at z
 change b.u8g81C M i<=_ at z
 simp only[u5k81C,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.dH7481C none).ugd i+
   ((∑v∈M,(b.dH7481C (some v)).ugd i)+9400*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev boxH7481C(M:Finset L):=uAAW81C (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem uBAg81C
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.us581C f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.u5k81C T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7481C v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.dH7481C v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k81C,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.uBP281C _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7481C (some (x m))).ugd i=0:=by
    apply KA.uBP281C
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP81C(N:aJY L (b.boxH7481C M))(m:N.m=2814)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7481C M)->L}
 (check:aq9 (b.us581C f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7481C M).W<b.u8g81C M i+5*(9400*T.card+20000*Df D t+2814*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.u5k81C T i)
  (fun x hx e=>ex x (b.uCTO81C T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg81C f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg81C f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI81C w T i
 rw[m]
 omega
end
section
def uARL81C(M:Finset L):Prop:=
 RangeH7481C (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf81C(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:AccountH7481C D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.uARL81C M/\5*(b.boxH7481C M).W<b.u8g81C M i+5*(9400*l+20000*Df D t+2814*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls81C (a:=(S i).natDegree) ps wf (aGG D) (by have z:D.n0+D.n1+D.n3<=24100:=(by exact_mod_cast pay.base.2.1);omega) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.uDHs81C (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def capH7481C(q:ℕ):aax:=
 ⟨true,969,10666667810,129,129,427717,9959774840,(if q=1 then 20624345498 else 36269893160),0,0⟩
theorem uBkc81C{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+2500*z0.card+6000*z1.card<=11900*1476421+315000000)
 (k0:∀i∈z0,9400<=v i)(k1:∀i∈z1,5900<=v i)(k2:∀i:I,i∉z0->i∉z1->11900<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5950:ℤ)*((T.card:ℤ)-1476421)<=315000000:=by
 have lb (i:I):11900<=v i+(if i∈z0 then 2500 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2500 else 0)<=2500*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2500 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem payH7481C{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.uARL81C M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=16877)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*410000000)
 (wt:tG Q wY<=(b.boxH7481C M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,9400<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,5900<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->11900<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (uBYN81C ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+2500*z0.card+6000*(ugf D t).card<=11900*1476421+315000000:=by
  rw[z0c]
  change tG Q wY<=uug81C _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 5950 16877 (q*410000000) 21500000000 315000000
   (capH7481C q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>uBkc81C (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns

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
def uug81D(F n j r reg n3:ℕ):ℕ:=
 (5460051547*1000000000000+1270340*F+4139220945000000*n+
  14031641642000000*j+84285220000000*r-
  1068413855000000*reg-2195199869000000*n3)/1000000000000
def uAAW81D(F n j r reg n3:ℕ):Box:=⟨1048575,uug81D F n j r reg n3,15751,410000000,by decide⟩
structure RangeH7481D (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:10*reg+21*n3<=21240000
 joint1:j<=n1
 defic:uug81D F n j r reg n3+1700*n+6000*(n1-j)<=11100*1476421+315000000
theorem uBYN81D{F n j r k reg n3 n1:ℕ}(h:RangeH7481D F n j r k reg n3 n1):uug81D F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhw81D(F n j r reg n3:ℕ)(h56:10*reg+21*n3<=21240000):
 let L:=uug81D F n j r reg n3
 1000000000000*L+1068413855000000*reg+2195199869000000*n3 <=
   5460051547*1000000000000+1270340*F+4139220945000000*n+
   14031641642000000*j+84285220000000*r /\
 5460051547*1000000000000+1270340*F+4139220945000000*n+
   14031641642000000*j+84285220000000*r <
   1000000000000*(L+1)+1068413855000000*reg+2195199869000000*n3:=by
 dsimp only
 set S:=5460051547*1000000000000+1270340*F+4139220945000000*n+
   14031641642000000*j+84285220000000*r
 have hs:1068413855000000*reg+2195199869000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-1068413855000000*reg-2195199869000000*n3+1068413855000000*reg+2195199869000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-1068413855000000*reg-2195199869000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-1068413855000000*reg-2195199869000000*n3) (b:=1000000000000) (by decide)
 unfold uug81D
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHW81D{F n j r k reg n3 n1:ℕ}(h:RangeH7481D F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw81D F n j r reg n3 many).2
 omega
theorem uCC981D{F n j r k reg n3 n1 A:ℕ}(h:RangeH7481D F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    129244588127715937500000*(n1-j)+
    (3*(410000000+1)*189220762500000+2500000*11099*11100*11101)*reg+
    (3*(410000000+1)*277957500000000+2500000*16999*17000*17001)*n3 <=
    3*(410000000+1)*100050*F+
    2500000*((3*(410000000+1)*9400*9401-9399*9400*9401)*n+
             (3*(410000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 1629 (uug81D F n j r reg n3+410000000*r+15751*k) 1048575)<
 Fintype.card (Col (uAAW81D F n j r reg n3)):=by
 have c:=a2m (uAAW81D F n j r reg n3)
 simp only[uAAW81D] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=uAhw81D F n j r reg n3 h56
 have auZ:1048575*1629<=uug81D F n j r reg n3+410000000*r+15751*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 1629 (uug81D F n j r reg n3+410000000*r+15751*k) 1048575 auZ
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
theorem uBls81D{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:uAZP81D ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)(small81:v<=24100)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+25500*1476421+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+25500*(l+j))(degree:db<=g+a):
 RangeH7481D F n j db (db+dt+ix) reg v m /\
 5*uug81D F n j db reg v<E+5*(9400*l+20000*j+1629*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:10*reg+21*v<=21240000:=by clear*-shape small81;omega
 obtain⟨hlo,_⟩:=uAhw81D F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug81D F n j db reg v:ℤ)+1068413855000000*reg+2195199869000000*v <=
   5460051547*1000000000000+1270340*F+4139220945000000*n+
   14031641642000000*j+84285220000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uug81D F n j db reg v:ℤ)+1700*n+6000*((m-j:ℕ):ℤ)<=11100*1476421+315000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+25500*1476421+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+25500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uug81D F n j db reg v:ℤ)<E+5*(9400*l+20000*j+1629*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def uACR81D(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def triple81D (D:kA) : Finset (Option L) :=
 (ME.UM.uko D).image (fun i=>some (x i))
theorem triple81D_iff {i:I}:some (x i)∈triple81D D ↔ D.k i=3:=by
 constructor
 ·intro h
  obtain⟨j,hj,he⟩:=Finset.mem_image.mp h
  have:=aer (Option.some.inj he)
  subst j
  exact(Finset.mem_filter.mp hj).2
 ·intro h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
def reduction81D(D:kA)(v:Option L):ℕ :=15000+(if v∈triple81D D then 0 else 0)
def u0l81D(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if uACR81D D v k/\10000+reduction81D D v<=a.d.wt k then a.d.wt k-reduction81D D v else a.d.wt k
def urC81D(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,u0l81D a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold u0l81D reduction81D
  split_ifs<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem uA8d81D(D:kA)(v:Option L)(k:List L):
 (a.urC81D D v).d.wt k<=a.d.wt k:=by
 change u0l81D a D v k<=a.d.wt k
 unfold u0l81D
 split<;>omega
theorem uCW681D(D:kA)(v:Option L)(k:List L):
 (a.urC81D D v).UD k<=a.UD k:=by
 have h:=a.uA8d81D D v k
 unfold UD scale
 omega
theorem uBP281D(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.urC81D D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.uCW681D D v k
theorem uAVS81D{i:I}(hi:D.k i=2){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+15000<=t):
 (a.urC81D D (some (x i))).UD [y D i]=scale (t-15000):=by
 have h:uACR81D D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inl hi⟩
 change scale (u0l81D a D (some (x i)) [y D i])=_
 rw[u0l81D,reduction81D,if_neg (show some (x i)∉triple81D D from fun h=>by have h3:=triple81D_iff.mp h;omega),Nat.add_zero,hw,ite_eq_left ⟨h,ht⟩]
theorem uAVT81D{i:I}(hi:D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+(15000+0)<=t):
 (a.urC81D D (some (x i))).UD [y D i]=scale (t-(15000+0)):=by
 have h:uACR81D D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inl hi)⟩
 change scale (u0l81D a D (some (x i)) [y D i])=_
 rw[u0l81D,reduction81D,if_pos (triple81D_iff.mpr hi),hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t81D{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.urC81D D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-15000):=by
 have h:uACR81D D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l81D a D (some (x i)) [y D i])=_
 rw[u0l81D,reduction81D,if_neg (show some (x i)∉triple81D D from fun h=>by have h3:=triple81D_iff.mp h;omega),Nat.add_zero,ite_eq_left ⟨h,by omega⟩]
theorem oneH7481D(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.urC81D D v).UD k) 410000000))<=3*(410000000+1)*100050*(a.d.wt k)^2:=by
 exact((a.urC81D D v).bcV 410000000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d81D D v k) _))
theorem allH7481D(D:kA)(v:Option L) :
 2500000*(6*(a.urC81D D v).uf3 410000000)<=3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7481D D v hj
theorem uDP381D(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.urC81D D v).UD k=11100):
 2500000*(6*(a.urC81D D v).uf3 410000000)+
  (3*(410000000+1)*189220762500000+2500000*11099*11100*11101)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81D D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481D D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 11100 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB81D(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.urC81D D v).UD k=17000):
 2500000*(6*(a.urC81D D v).uf3 410000000)+
  (3*(410000000+1)*277957500000000+2500000*16999*17000*17001)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81D D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481D D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 17000 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPv81D(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:42500<=a.d.wt [y D i]):
 2500000*(6*(a.urC81D D (some (x i))).uf3 410000000)+129244588127715937500000<=
  3*(410000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.urC81D D v).UD k) 410000000))+129244588127715937500000<=
      3*(410000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.urC81D D (some (x i))).UD [y D i]) 410000000))+_<=_
  rw[a.uA8t81D hi (by omega)]
  change 42500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-15000)=b-3000:=by change scale (a.d.wt k-15000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8500
  ·rw[heq]
   have ht:=uk8 5500 410000000 (by decide)
   rw[show (8500:ℕ)-3000=5500 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8501<=b by omega)
   rw[hq,show 8501+q-3000=5501+q by omega]
   have h1:=bEM (5501+q) 410000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81D D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7481D D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev dH7481D(v:Option L):KA:=(b.d v).urC81D D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def us581D(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.dH7481D z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 9400)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY81D(M:Finset L):
 ug2.aqR 410000000 (b.us581D f h u₀ u₁ M)=
   (∑v∈MA M,(b.dH7481D v).uf3 410000000)+
   Z₀.card*Fintype.card (aak 9400 410000000)+
   Df D t*Fintype.card (aak 20000 410000000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.us581D f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7481D x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us581D f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=9400:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.us581D f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.dH7481D x_1.val).UD x_2.val) 410000000))=
   ∑v∈MA M,(b.dH7481D v).uf3 410000000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.dH7481D v).uf3 410000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.dH7481D i.val).UD k) 410000000))
 rw[hL]
include w
theorem uDJ881D(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.dH7481D v).uf3 410000000))+
  (3*(410000000+1)*189220762500000+2500000*11099*11100*11101)*(regular D).card+
  (3*(410000000+1)*277957500000000+2500000*16999*17000*17001)*D.n3+
  129244588127715937500000*(ugf D t).card <=
  3*(410000000+1)*100050*b.ac8 M:=by
 let Creg:=3*(410000000+1)*189220762500000+2500000*11099*11100*11101
 let C3:=3*(410000000+1)*277957500000000+2500000*16999*17000*17001
 let C1:ℕ:=129244588127715937500000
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
 change 2500000*(6*(∑v∈MA M,(b.dH7481D v).uf3 410000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  obtain⟨hk,HW,_⟩:=(b.mark13Raw i ht).2 hi1
  have hw:42500<=(b.d (some (x i))).d.wt [y D i]:=by split at HW<;>omega
  exact(b.d _).uDPv81D D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).uDP381D D (some (x i)) mi mw ((b.d (some (x i))).uAVS81D (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).uDQB81D D (some (x i)) mi mw ((b.d (some (x i))).uAVT81D (D:=D) (i:=i) hk3 mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).allH7481D D v
theorem uC9J81D(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:RangeH7481D (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW81D (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.us581D f h u₀ u₁ M)+
  Fintype.card (auO 1629 (B.W+410000000*r.natDegree+15751*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC981D a (aGG D)
 dsimp only[uAAW81D]
 rw[b.uBVY81D,zn]
 have sv:=b.uDJ881D w cl kcap
 have htn:=uk8 9400 410000000 (by decide)
 have htj:=uk8 20000 410000000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 9400 410000000))+D.n0*((9400-1)*9400*(9400+1))=D.n0*(3*9400*(9400+1)*(410000000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 9400 410000000))+D.n0*((9400-1)*9400*(9400+1))
      = D.n0*(6*Fintype.card (aak 9400 410000000)+(9400-1)*9400*(9400+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(410000000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 410000000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO581D
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.us581D f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 11100:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS81D (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581D,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481D,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx81D
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us581D f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 17000:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVT81D (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581D,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481D,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp81D
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,5100<=k/\∃j,b.us581D f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.dH7481D (some (x i))).UD [y D i],by rw[dH7481D,KA.uA8t81D _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us581D,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh81D(i:I)(hi:i∈Z₀):
 ∃j,b.us581D f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 9400:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD81D(i:I)(hi:i∈Nq D t):
 ∃j,b.us581D f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g81D(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.dH7481D v).OT i
theorem uDHs81D(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.u8g81D M i+15000*good D P S t i Z₀+0*D.n3:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 15000 else 0)<=15000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 have sub3:∑v∈MA M,(if v∈KA.triple81D D then 0 else 0)<=0*D.n3:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  apply Nat.mul_le_mul_left
  refine (Finset.card_le_card (show _⊆KA.triple81D D from fun j hj=>(Finset.mem_filter.mp hj).2)).trans ?_
  refine Finset.card_image_le.trans ?_
  unfold uko kA.n3
  apply Finset.card_le_card
  intro j hj
  have h:=(Finset.mem_filter.mp hj).2
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  omega
 rw[Nat.add_assoc]
 refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add sub sub3) _)
 rw[<-Finset.sum_add_distrib]
 unfold acw u8g81D
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.uACR81D D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.uACR81D D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
 have lim:KA.reduction81D D v*Uv.card<=(if v∈V then 15000 else 0)+(if v∈KA.triple81D D then 0 else 0):=by
  unfold KA.reduction81D
  by_cases nh:v∈V
  ·rw[if_pos nh]
   exact (Nat.mul_le_mul_left _ count).trans (le_of_eq (Nat.mul_one _))
  ·rw[if_neg nh]
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[KA.points,KA.points,mul_comm (KA.reduction81D D v),<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.u0l81D d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.u0l81D
 by_cases sc:d.af0 i k<;>by_cases goal:KA.uACR81D D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5k81D(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.dH7481D none).ugd i
 | some v=>(b.dH7481D (some v)).ugd i+ukJ T 9400 v+ukJ (Nq D t) 20000 v
theorem uCTO81D(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.u5k81D T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7481D (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k81D,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem uBTF81D(M:Finset L)
 (h:RangeH7481D (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=uCHW81D h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjI81D(T:Finset I)(i:K):
 b.u8g81D M i+5*(9400*T.card+20000*Df D t)<=
  5*(b.u5k81D T i none+∑v∈M,b.u5k81D T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.dH7481D v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.dH7481D v).ugd i)] at z
 change b.u8g81D M i<=_ at z
 simp only[u5k81D,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.dH7481D none).ugd i+
   ((∑v∈M,(b.dH7481D (some v)).ugd i)+9400*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev boxH7481D(M:Finset L):=uAAW81D (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem uBAg81D
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.us581D f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.u5k81D T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7481D v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.dH7481D v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k81D,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.uBP281D _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7481D (some (x m))).ugd i=0:=by
    apply KA.uBP281D
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP81D(N:aJY L (b.boxH7481D M))(m:N.m=1629)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7481D M)->L}
 (check:aq9 (b.us581D f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7481D M).W<b.u8g81D M i+5*(9400*T.card+20000*Df D t+1629*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.u5k81D T i)
  (fun x hx e=>ex x (b.uCTO81D T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg81D f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg81D f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI81D w T i
 rw[m]
 omega
end
section
def uARL81D(M:Finset L):Prop:=
 RangeH7481D (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf81D(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:AccountH7481D D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.uARL81D M/\5*(b.boxH7481D M).W<b.u8g81D M i+5*(9400*l+20000*Df D t+1629*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls81D (a:=(S i).natDegree) ps wf (aGG D) (by have z:D.n0+D.n1+D.n3<=24100:=(by exact_mod_cast pay.base.2.1);omega) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.uDHs81D (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def capH7481D(q:ℕ):aax:=
 ⟨true,969,10666667810,129,129,427717,9959774840,(if q=1 then 20624345498 else 36269893160),0,0⟩
theorem uBkc81D{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+1700*z0.card+6000*z1.card<=11100*1476421+315000000)
 (k0:∀i∈z0,9400<=v i)(k1:∀i∈z1,5100<=v i)(k2:∀i:I,i∉z0->i∉z1->11100<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5550:ℤ)*((T.card:ℤ)-1476421)<=315000000:=by
 have lb (i:I):11100<=v i+(if i∈z0 then 1700 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 1700 else 0)<=1700*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 1700 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem payH7481D{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.uARL81D M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=15751)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*410000000)
 (wt:tG Q wY<=(b.boxH7481D M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,9400<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,5100<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->11100<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (uBYN81D ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+1700*z0.card+6000*(ugf D t).card<=11100*1476421+315000000:=by
  rw[z0c]
  change tG Q wY<=uug81D _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 5550 15751 (q*410000000) 21500000000 315000000
   (capH7481D q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>uBkc81D (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns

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
def uug81E(F n j r reg n3:ℕ):ℕ:=
 (6485283442*1000000000000+1205664*F+4669088674000000*n+
  13107565009000000*j+1491445000000*r-
  811572661000000*reg-1667703301000000*n3)/1000000000000
def uAAW81E(F n j r reg n3:ℕ):Box:=⟨1048575,uug81E F n j r reg n3,16596,410000000,by decide⟩
structure RangeH7481E (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:10*reg+21*n3<=21240000
 joint1:j<=n1
 defic:uug81E F n j r reg n3+750*n+6000*(n1-j)<=11700*1476421+315000000
theorem uBYN81E{F n j r k reg n3 n1:ℕ}(h:RangeH7481E F n j r k reg n3 n1):uug81E F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhw81E(F n j r reg n3:ℕ)(h56:10*reg+21*n3<=21240000):
 let L:=uug81E F n j r reg n3
 1000000000000*L+811572661000000*reg+1667703301000000*n3 <=
   6485283442*1000000000000+1205664*F+4669088674000000*n+
   13107565009000000*j+1491445000000*r /\
 6485283442*1000000000000+1205664*F+4669088674000000*n+
   13107565009000000*j+1491445000000*r <
   1000000000000*(L+1)+811572661000000*reg+1667703301000000*n3:=by
 dsimp only
 set S:=6485283442*1000000000000+1205664*F+4669088674000000*n+
   13107565009000000*j+1491445000000*r
 have hs:811572661000000*reg+1667703301000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-811572661000000*reg-1667703301000000*n3+811572661000000*reg+1667703301000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-811572661000000*reg-1667703301000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-811572661000000*reg-1667703301000000*n3) (b:=1000000000000) (by decide)
 unfold uug81E
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHW81E{F n j r k reg n3 n1:ℕ}(h:RangeH7481E F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw81E F n j r reg n3 many).2
 omega
theorem uCC981E{F n j r k reg n3 n1 A:ℕ}(h:RangeH7481E F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    107840894590509937500000*(n1-j)+
    (3*(410000000+1)*155019262500000+2500000*11699*11700*11701)*reg+
    (3*(410000000+1)*226056000000000+2500000*17599*17600*17601)*n3 <=
    3*(410000000+1)*100050*F+
    2500000*((3*(410000000+1)*10950*10951-10949*10950*10951)*n+
             (3*(410000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 222 (uug81E F n j r reg n3+410000000*r+16596*k) 1048575)<
 Fintype.card (Col (uAAW81E F n j r reg n3)):=by
 have c:=a2m (uAAW81E F n j r reg n3)
 simp only[uAAW81E] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=uAhw81E F n j r reg n3 h56
 have auZ:1048575*222<=uug81E F n j r reg n3+410000000*r+16596*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 222 (uug81E F n j r reg n3+410000000*r+16596*k) 1048575 auZ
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
theorem uBls81E{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:uAZP81E ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)(small81:v<=24100)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+28500*1476421+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+28500*(l+j))(degree:db<=g+a):
 RangeH7481E F n j db (db+dt+ix) reg v m /\
 5*uug81E F n j db reg v<E+5*(10950*l+20000*j+222*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:10*reg+21*v<=21240000:=by clear*-shape small81;omega
 obtain⟨hlo,_⟩:=uAhw81E F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug81E F n j db reg v:ℤ)+811572661000000*reg+1667703301000000*v <=
   6485283442*1000000000000+1205664*F+4669088674000000*n+
   13107565009000000*j+1491445000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uug81E F n j db reg v:ℤ)+750*n+6000*((m-j:ℕ):ℤ)<=11700*1476421+315000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+28500*1476421+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+28500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uug81E F n j db reg v:ℤ)<E+5*(10950*l+20000*j+222*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def uACR81E(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def triple81E (D:kA) : Finset (Option L) :=
 (ME.UM.uko D).image (fun i=>some (x i))
theorem triple81E_iff {i:I}:some (x i)∈triple81E D ↔ D.k i=3:=by
 constructor
 ·intro h
  obtain⟨j,hj,he⟩:=Finset.mem_image.mp h
  have:=aer (Option.some.inj he)
  subst j
  exact(Finset.mem_filter.mp hj).2
 ·intro h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
def reduction81E(D:kA)(v:Option L):ℕ :=12000+(if v∈triple81E D then 0 else 0)
def u0l81E(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if uACR81E D v k/\10000+reduction81E D v<=a.d.wt k then a.d.wt k-reduction81E D v else a.d.wt k
def urC81E(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,u0l81E a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold u0l81E reduction81E
  split_ifs<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem uA8d81E(D:kA)(v:Option L)(k:List L):
 (a.urC81E D v).d.wt k<=a.d.wt k:=by
 change u0l81E a D v k<=a.d.wt k
 unfold u0l81E
 split<;>omega
theorem uCW681E(D:kA)(v:Option L)(k:List L):
 (a.urC81E D v).UD k<=a.UD k:=by
 have h:=a.uA8d81E D v k
 unfold UD scale
 omega
theorem uBP281E(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.urC81E D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.uCW681E D v k
theorem uAVS81E{i:I}(hi:D.k i=2){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+12000<=t):
 (a.urC81E D (some (x i))).UD [y D i]=scale (t-12000):=by
 have h:uACR81E D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inl hi⟩
 change scale (u0l81E a D (some (x i)) [y D i])=_
 rw[u0l81E,reduction81E,if_neg (show some (x i)∉triple81E D from fun h=>by have h3:=triple81E_iff.mp h;omega),Nat.add_zero,hw,ite_eq_left ⟨h,ht⟩]
theorem uAVT81E{i:I}(hi:D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+(12000+0)<=t):
 (a.urC81E D (some (x i))).UD [y D i]=scale (t-(12000+0)):=by
 have h:uACR81E D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inl hi)⟩
 change scale (u0l81E a D (some (x i)) [y D i])=_
 rw[u0l81E,reduction81E,if_pos (triple81E_iff.mpr hi),hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t81E{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.urC81E D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-12000):=by
 have h:uACR81E D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l81E a D (some (x i)) [y D i])=_
 rw[u0l81E,reduction81E,if_neg (show some (x i)∉triple81E D from fun h=>by have h3:=triple81E_iff.mp h;omega),Nat.add_zero,ite_eq_left ⟨h,by omega⟩]
theorem oneH7481E(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.urC81E D v).UD k) 410000000))<=3*(410000000+1)*100050*(a.d.wt k)^2:=by
 exact((a.urC81E D v).bcV 410000000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d81E D v k) _))
theorem allH7481E(D:kA)(v:Option L) :
 2500000*(6*(a.urC81E D v).uf3 410000000)<=3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7481E D v hj
theorem uDP381E(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.urC81E D v).UD k=11700):
 2500000*(6*(a.urC81E D v).uf3 410000000)+
  (3*(410000000+1)*155019262500000+2500000*11699*11700*11701)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81E D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481E D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 11700 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB81E(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.urC81E D v).UD k=17600):
 2500000*(6*(a.urC81E D v).uf3 410000000)+
  (3*(410000000+1)*226056000000000+2500000*17599*17600*17601)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81E D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481E D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 17600 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPv81E(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:42500<=a.d.wt [y D i]):
 2500000*(6*(a.urC81E D (some (x i))).uf3 410000000)+107840894590509937500000<=
  3*(410000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.urC81E D v).UD k) 410000000))+107840894590509937500000<=
      3*(410000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.urC81E D (some (x i))).UD [y D i]) 410000000))+_<=_
  rw[a.uA8t81E hi (by omega)]
  change 42500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-12000)=b-2400:=by change scale (a.d.wt k-12000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8500
  ·rw[heq]
   have ht:=uk8 6100 410000000 (by decide)
   rw[show (8500:ℕ)-2400=6100 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8501<=b by omega)
   rw[hq,show 8501+q-2400=6101+q by omega]
   have h1:=bEM (6101+q) 410000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81E D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7481E D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev dH7481E(v:Option L):KA:=(b.d v).urC81E D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def us581E(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.dH7481E z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10950)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY81E(M:Finset L):
 ug2.aqR 410000000 (b.us581E f h u₀ u₁ M)=
   (∑v∈MA M,(b.dH7481E v).uf3 410000000)+
   Z₀.card*Fintype.card (aak 10950 410000000)+
   Df D t*Fintype.card (aak 20000 410000000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.us581E f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7481E x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us581E f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10950:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.us581E f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.dH7481E x_1.val).UD x_2.val) 410000000))=
   ∑v∈MA M,(b.dH7481E v).uf3 410000000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.dH7481E v).uf3 410000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.dH7481E i.val).UD k) 410000000))
 rw[hL]
include w
theorem uDJ881E(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.dH7481E v).uf3 410000000))+
  (3*(410000000+1)*155019262500000+2500000*11699*11700*11701)*(regular D).card+
  (3*(410000000+1)*226056000000000+2500000*17599*17600*17601)*D.n3+
  107840894590509937500000*(ugf D t).card <=
  3*(410000000+1)*100050*b.ac8 M:=by
 let Creg:=3*(410000000+1)*155019262500000+2500000*11699*11700*11701
 let C3:=3*(410000000+1)*226056000000000+2500000*17599*17600*17601
 let C1:ℕ:=107840894590509937500000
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
 change 2500000*(6*(∑v∈MA M,(b.dH7481E v).uf3 410000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  obtain⟨hk,HW,_⟩:=(b.mark13Raw i ht).2 hi1
  have hw:42500<=(b.d (some (x i))).d.wt [y D i]:=by split at HW<;>omega
  exact(b.d _).uDPv81E D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).uDP381E D (some (x i)) mi mw ((b.d (some (x i))).uAVS81E (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).uDQB81E D (some (x i)) mi mw ((b.d (some (x i))).uAVT81E (D:=D) (i:=i) hk3 mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).allH7481E D v
theorem uC9J81E(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:RangeH7481E (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW81E (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.us581E f h u₀ u₁ M)+
  Fintype.card (auO 222 (B.W+410000000*r.natDegree+16596*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC981E a (aGG D)
 dsimp only[uAAW81E]
 rw[b.uBVY81E,zn]
 have sv:=b.uDJ881E w cl kcap
 have htn:=uk8 10950 410000000 (by decide)
 have htj:=uk8 20000 410000000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 10950 410000000))+D.n0*((10950-1)*10950*(10950+1))=D.n0*(3*10950*(10950+1)*(410000000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 10950 410000000))+D.n0*((10950-1)*10950*(10950+1))
      = D.n0*(6*Fintype.card (aak 10950 410000000)+(10950-1)*10950*(10950+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(410000000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 410000000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO581E
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.us581E f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 11700:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS81E (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581E,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481E,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx81E
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us581E f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 17600:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVT81E (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581E,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481E,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp81E
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,5700<=k/\∃j,b.us581E f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.dH7481E (some (x i))).UD [y D i],by rw[dH7481E,KA.uA8t81E _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us581E,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh81E(i:I)(hi:i∈Z₀):
 ∃j,b.us581E f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 10950:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD81E(i:I)(hi:i∈Nq D t):
 ∃j,b.us581E f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g81E(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.dH7481E v).OT i
theorem uDHs81E(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.u8g81E M i+12000*good D P S t i Z₀+0*D.n3:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 12000 else 0)<=12000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 have sub3:∑v∈MA M,(if v∈KA.triple81E D then 0 else 0)<=0*D.n3:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  apply Nat.mul_le_mul_left
  refine (Finset.card_le_card (show _⊆KA.triple81E D from fun j hj=>(Finset.mem_filter.mp hj).2)).trans ?_
  refine Finset.card_image_le.trans ?_
  unfold uko kA.n3
  apply Finset.card_le_card
  intro j hj
  have h:=(Finset.mem_filter.mp hj).2
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  omega
 rw[Nat.add_assoc]
 refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add sub sub3) _)
 rw[<-Finset.sum_add_distrib]
 unfold acw u8g81E
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.uACR81E D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.uACR81E D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
 have lim:KA.reduction81E D v*Uv.card<=(if v∈V then 12000 else 0)+(if v∈KA.triple81E D then 0 else 0):=by
  unfold KA.reduction81E
  by_cases nh:v∈V
  ·rw[if_pos nh]
   exact (Nat.mul_le_mul_left _ count).trans (le_of_eq (Nat.mul_one _))
  ·rw[if_neg nh]
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[KA.points,KA.points,mul_comm (KA.reduction81E D v),<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.u0l81E d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.u0l81E
 by_cases sc:d.af0 i k<;>by_cases goal:KA.uACR81E D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5k81E(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.dH7481E none).ugd i
 | some v=>(b.dH7481E (some v)).ugd i+ukJ T 10950 v+ukJ (Nq D t) 20000 v
theorem uCTO81E(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.u5k81E T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7481E (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k81E,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem uBTF81E(M:Finset L)
 (h:RangeH7481E (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=uCHW81E h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjI81E(T:Finset I)(i:K):
 b.u8g81E M i+5*(10950*T.card+20000*Df D t)<=
  5*(b.u5k81E T i none+∑v∈M,b.u5k81E T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.dH7481E v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.dH7481E v).ugd i)] at z
 change b.u8g81E M i<=_ at z
 simp only[u5k81E,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.dH7481E none).ugd i+
   ((∑v∈M,(b.dH7481E (some v)).ugd i)+10950*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev boxH7481E(M:Finset L):=uAAW81E (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem uBAg81E
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.us581E f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.u5k81E T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7481E v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.dH7481E v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k81E,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.uBP281E _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7481E (some (x m))).ugd i=0:=by
    apply KA.uBP281E
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP81E(N:aJY L (b.boxH7481E M))(m:N.m=222)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7481E M)->L}
 (check:aq9 (b.us581E f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7481E M).W<b.u8g81E M i+5*(10950*T.card+20000*Df D t+222*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.u5k81E T i)
  (fun x hx e=>ex x (b.uCTO81E T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg81E f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg81E f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI81E w T i
 rw[m]
 omega
end
section
def uARL81E(M:Finset L):Prop:=
 RangeH7481E (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf81E(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:AccountH7481E D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.uARL81E M/\5*(b.boxH7481E M).W<b.u8g81E M i+5*(10950*l+20000*Df D t+222*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls81E (a:=(S i).natDegree) ps wf (aGG D) (by have z:D.n0+D.n1+D.n3<=24100:=(by exact_mod_cast pay.base.2.1);omega) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.uDHs81E (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def capH7481E(q:ℕ):aax:=
 ⟨true,969,10666667810,129,129,427717,9959774840,(if q=1 then 20624345498 else 36269893160),0,0⟩
theorem uBkc81E{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+750*z0.card+6000*z1.card<=11700*1476421+315000000)
 (k0:∀i∈z0,10950<=v i)(k1:∀i∈z1,5700<=v i)(k2:∀i:I,i∉z0->i∉z1->11700<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5850:ℤ)*((T.card:ℤ)-1476421)<=315000000:=by
 have lb (i:I):11700<=v i+(if i∈z0 then 750 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 750 else 0)<=750*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 750 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem payH7481E{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.uARL81E M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=16596)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*410000000)
 (wt:tG Q wY<=(b.boxH7481E M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10950<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,5700<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->11700<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (uBYN81E ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+750*z0.card+6000*(ugf D t).card<=11700*1476421+315000000:=by
  rw[z0c]
  change tG Q wY<=uug81E _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 5850 16596 (q*410000000) 21500000000 315000000
   (capH7481E q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>uBkc81E (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns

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
def uug81F(F n j r reg n3:ℕ):ℕ:=
 (5460053360*1000000000000+1270341*F+3682108383000000*n+
  14031647362000000*j+251446388000000*r-
  1068414290000000*reg-2195200764000000*n3)/1000000000000
def uAAW81F(F n j r reg n3:ℕ):Box:=⟨1048575,uug81F F n j r reg n3,15751,410000000,by decide⟩
structure RangeH7481F (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:10*reg+21*n3<=21240000
 joint1:j<=n1
 defic:uug81F F n j r reg n3+2500*n+6000*(n1-j)<=11100*1476421+315000000
theorem uBYN81F{F n j r k reg n3 n1:ℕ}(h:RangeH7481F F n j r k reg n3 n1):uug81F F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhw81F(F n j r reg n3:ℕ)(h56:10*reg+21*n3<=21240000):
 let L:=uug81F F n j r reg n3
 1000000000000*L+1068414290000000*reg+2195200764000000*n3 <=
   5460053360*1000000000000+1270341*F+3682108383000000*n+
   14031647362000000*j+251446388000000*r /\
 5460053360*1000000000000+1270341*F+3682108383000000*n+
   14031647362000000*j+251446388000000*r <
   1000000000000*(L+1)+1068414290000000*reg+2195200764000000*n3:=by
 dsimp only
 set S:=5460053360*1000000000000+1270341*F+3682108383000000*n+
   14031647362000000*j+251446388000000*r
 have hs:1068414290000000*reg+2195200764000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-1068414290000000*reg-2195200764000000*n3+1068414290000000*reg+2195200764000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-1068414290000000*reg-2195200764000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-1068414290000000*reg-2195200764000000*n3) (b:=1000000000000) (by decide)
 unfold uug81F
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHW81F{F n j r k reg n3 n1:ℕ}(h:RangeH7481F F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw81F F n j r reg n3 many).2
 omega
theorem uCC981F{F n j r k reg n3 n1 A:ℕ}(h:RangeH7481F F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    129244588127715937500000*(n1-j)+
    (3*(410000000+1)*189220762500000+2500000*11099*11100*11101)*reg+
    (3*(410000000+1)*277957500000000+2500000*16999*17000*17001)*n3 <=
    3*(410000000+1)*100050*F+
    2500000*((3*(410000000+1)*8600*8601-8599*8600*8601)*n+
             (3*(410000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 2814 (uug81F F n j r reg n3+410000000*r+15751*k) 1048575)<
 Fintype.card (Col (uAAW81F F n j r reg n3)):=by
 have c:=a2m (uAAW81F F n j r reg n3)
 simp only[uAAW81F] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=uAhw81F F n j r reg n3 h56
 have auZ:1048575*2814<=uug81F F n j r reg n3+410000000*r+15751*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2814 (uug81F F n j r reg n3+410000000*r+15751*k) 1048575 auZ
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
theorem uBls81F{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:uAZP81F ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)(small81:v<=24100)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+25500*1476421+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+25500*(l+j))(degree:db<=g+a):
 RangeH7481F F n j db (db+dt+ix) reg v m /\
 5*uug81F F n j db reg v<E+5*(8600*l+20000*j+2814*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:10*reg+21*v<=21240000:=by clear*-shape small81;omega
 obtain⟨hlo,_⟩:=uAhw81F F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug81F F n j db reg v:ℤ)+1068414290000000*reg+2195200764000000*v <=
   5460053360*1000000000000+1270341*F+3682108383000000*n+
   14031647362000000*j+251446388000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uug81F F n j db reg v:ℤ)+2500*n+6000*((m-j:ℕ):ℤ)<=11100*1476421+315000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+25500*1476421+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+25500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uug81F F n j db reg v:ℤ)<E+5*(8600*l+20000*j+2814*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def uACR81F(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def triple81F (D:kA) : Finset (Option L) :=
 (ME.UM.uko D).image (fun i=>some (x i))
theorem triple81F_iff {i:I}:some (x i)∈triple81F D ↔ D.k i=3:=by
 constructor
 ·intro h
  obtain⟨j,hj,he⟩:=Finset.mem_image.mp h
  have:=aer (Option.some.inj he)
  subst j
  exact(Finset.mem_filter.mp hj).2
 ·intro h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
def reduction81F(D:kA)(v:Option L):ℕ :=15000+(if v∈triple81F D then 0 else 0)
def u0l81F(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if uACR81F D v k/\10000+reduction81F D v<=a.d.wt k then a.d.wt k-reduction81F D v else a.d.wt k
def urC81F(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,u0l81F a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold u0l81F reduction81F
  split_ifs<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem uA8d81F(D:kA)(v:Option L)(k:List L):
 (a.urC81F D v).d.wt k<=a.d.wt k:=by
 change u0l81F a D v k<=a.d.wt k
 unfold u0l81F
 split<;>omega
theorem uCW681F(D:kA)(v:Option L)(k:List L):
 (a.urC81F D v).UD k<=a.UD k:=by
 have h:=a.uA8d81F D v k
 unfold UD scale
 omega
theorem uBP281F(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.urC81F D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.uCW681F D v k
theorem uAVS81F{i:I}(hi:D.k i=2){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+15000<=t):
 (a.urC81F D (some (x i))).UD [y D i]=scale (t-15000):=by
 have h:uACR81F D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inl hi⟩
 change scale (u0l81F a D (some (x i)) [y D i])=_
 rw[u0l81F,reduction81F,if_neg (show some (x i)∉triple81F D from fun h=>by have h3:=triple81F_iff.mp h;omega),Nat.add_zero,hw,ite_eq_left ⟨h,ht⟩]
theorem uAVT81F{i:I}(hi:D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+(15000+0)<=t):
 (a.urC81F D (some (x i))).UD [y D i]=scale (t-(15000+0)):=by
 have h:uACR81F D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inl hi)⟩
 change scale (u0l81F a D (some (x i)) [y D i])=_
 rw[u0l81F,reduction81F,if_pos (triple81F_iff.mpr hi),hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t81F{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.urC81F D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-15000):=by
 have h:uACR81F D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l81F a D (some (x i)) [y D i])=_
 rw[u0l81F,reduction81F,if_neg (show some (x i)∉triple81F D from fun h=>by have h3:=triple81F_iff.mp h;omega),Nat.add_zero,ite_eq_left ⟨h,by omega⟩]
theorem oneH7481F(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.urC81F D v).UD k) 410000000))<=3*(410000000+1)*100050*(a.d.wt k)^2:=by
 exact((a.urC81F D v).bcV 410000000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d81F D v k) _))
theorem allH7481F(D:kA)(v:Option L) :
 2500000*(6*(a.urC81F D v).uf3 410000000)<=3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7481F D v hj
theorem uDP381F(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.urC81F D v).UD k=11100):
 2500000*(6*(a.urC81F D v).uf3 410000000)+
  (3*(410000000+1)*189220762500000+2500000*11099*11100*11101)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81F D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481F D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 11100 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB81F(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.urC81F D v).UD k=17000):
 2500000*(6*(a.urC81F D v).uf3 410000000)+
  (3*(410000000+1)*277957500000000+2500000*16999*17000*17001)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81F D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481F D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 17000 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPv81F(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:42500<=a.d.wt [y D i]):
 2500000*(6*(a.urC81F D (some (x i))).uf3 410000000)+129244588127715937500000<=
  3*(410000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.urC81F D v).UD k) 410000000))+129244588127715937500000<=
      3*(410000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.urC81F D (some (x i))).UD [y D i]) 410000000))+_<=_
  rw[a.uA8t81F hi (by omega)]
  change 42500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-15000)=b-3000:=by change scale (a.d.wt k-15000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8500
  ·rw[heq]
   have ht:=uk8 5500 410000000 (by decide)
   rw[show (8500:ℕ)-3000=5500 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8501<=b by omega)
   rw[hq,show 8501+q-3000=5501+q by omega]
   have h1:=bEM (5501+q) 410000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81F D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7481F D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev dH7481F(v:Option L):KA:=(b.d v).urC81F D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def us581F(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.dH7481F z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 8600)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY81F(M:Finset L):
 ug2.aqR 410000000 (b.us581F f h u₀ u₁ M)=
   (∑v∈MA M,(b.dH7481F v).uf3 410000000)+
   Z₀.card*Fintype.card (aak 8600 410000000)+
   Df D t*Fintype.card (aak 20000 410000000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.us581F f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7481F x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us581F f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=8600:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.us581F f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.dH7481F x_1.val).UD x_2.val) 410000000))=
   ∑v∈MA M,(b.dH7481F v).uf3 410000000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.dH7481F v).uf3 410000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.dH7481F i.val).UD k) 410000000))
 rw[hL]
include w
theorem uDJ881F(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.dH7481F v).uf3 410000000))+
  (3*(410000000+1)*189220762500000+2500000*11099*11100*11101)*(regular D).card+
  (3*(410000000+1)*277957500000000+2500000*16999*17000*17001)*D.n3+
  129244588127715937500000*(ugf D t).card <=
  3*(410000000+1)*100050*b.ac8 M:=by
 let Creg:=3*(410000000+1)*189220762500000+2500000*11099*11100*11101
 let C3:=3*(410000000+1)*277957500000000+2500000*16999*17000*17001
 let C1:ℕ:=129244588127715937500000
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
 change 2500000*(6*(∑v∈MA M,(b.dH7481F v).uf3 410000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  obtain⟨hk,HW,_⟩:=(b.mark13Raw i ht).2 hi1
  have hw:42500<=(b.d (some (x i))).d.wt [y D i]:=by split at HW<;>omega
  exact(b.d _).uDPv81F D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).uDP381F D (some (x i)) mi mw ((b.d (some (x i))).uAVS81F (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).uDQB81F D (some (x i)) mi mw ((b.d (some (x i))).uAVT81F (D:=D) (i:=i) hk3 mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).allH7481F D v
theorem uC9J81F(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:RangeH7481F (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW81F (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.us581F f h u₀ u₁ M)+
  Fintype.card (auO 2814 (B.W+410000000*r.natDegree+15751*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC981F a (aGG D)
 dsimp only[uAAW81F]
 rw[b.uBVY81F,zn]
 have sv:=b.uDJ881F w cl kcap
 have htn:=uk8 8600 410000000 (by decide)
 have htj:=uk8 20000 410000000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 8600 410000000))+D.n0*((8600-1)*8600*(8600+1))=D.n0*(3*8600*(8600+1)*(410000000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 8600 410000000))+D.n0*((8600-1)*8600*(8600+1))
      = D.n0*(6*Fintype.card (aak 8600 410000000)+(8600-1)*8600*(8600+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(410000000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 410000000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO581F
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.us581F f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 11100:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS81F (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581F,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481F,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx81F
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us581F f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 17000:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVT81F (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581F,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481F,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp81F
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,5100<=k/\∃j,b.us581F f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.dH7481F (some (x i))).UD [y D i],by rw[dH7481F,KA.uA8t81F _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us581F,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh81F(i:I)(hi:i∈Z₀):
 ∃j,b.us581F f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 8600:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD81F(i:I)(hi:i∈Nq D t):
 ∃j,b.us581F f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g81F(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.dH7481F v).OT i
theorem uDHs81F(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.u8g81F M i+15000*good D P S t i Z₀+0*D.n3:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 15000 else 0)<=15000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 have sub3:∑v∈MA M,(if v∈KA.triple81F D then 0 else 0)<=0*D.n3:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  apply Nat.mul_le_mul_left
  refine (Finset.card_le_card (show _⊆KA.triple81F D from fun j hj=>(Finset.mem_filter.mp hj).2)).trans ?_
  refine Finset.card_image_le.trans ?_
  unfold uko kA.n3
  apply Finset.card_le_card
  intro j hj
  have h:=(Finset.mem_filter.mp hj).2
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  omega
 rw[Nat.add_assoc]
 refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add sub sub3) _)
 rw[<-Finset.sum_add_distrib]
 unfold acw u8g81F
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.uACR81F D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.uACR81F D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
 have lim:KA.reduction81F D v*Uv.card<=(if v∈V then 15000 else 0)+(if v∈KA.triple81F D then 0 else 0):=by
  unfold KA.reduction81F
  by_cases nh:v∈V
  ·rw[if_pos nh]
   exact (Nat.mul_le_mul_left _ count).trans (le_of_eq (Nat.mul_one _))
  ·rw[if_neg nh]
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[KA.points,KA.points,mul_comm (KA.reduction81F D v),<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.u0l81F d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.u0l81F
 by_cases sc:d.af0 i k<;>by_cases goal:KA.uACR81F D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5k81F(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.dH7481F none).ugd i
 | some v=>(b.dH7481F (some v)).ugd i+ukJ T 8600 v+ukJ (Nq D t) 20000 v
theorem uCTO81F(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.u5k81F T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7481F (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k81F,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem uBTF81F(M:Finset L)
 (h:RangeH7481F (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=uCHW81F h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjI81F(T:Finset I)(i:K):
 b.u8g81F M i+5*(8600*T.card+20000*Df D t)<=
  5*(b.u5k81F T i none+∑v∈M,b.u5k81F T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.dH7481F v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.dH7481F v).ugd i)] at z
 change b.u8g81F M i<=_ at z
 simp only[u5k81F,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.dH7481F none).ugd i+
   ((∑v∈M,(b.dH7481F (some v)).ugd i)+8600*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev boxH7481F(M:Finset L):=uAAW81F (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem uBAg81F
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.us581F f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.u5k81F T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7481F v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.dH7481F v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k81F,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.uBP281F _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7481F (some (x m))).ugd i=0:=by
    apply KA.uBP281F
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP81F(N:aJY L (b.boxH7481F M))(m:N.m=2814)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7481F M)->L}
 (check:aq9 (b.us581F f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7481F M).W<b.u8g81F M i+5*(8600*T.card+20000*Df D t+2814*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.u5k81F T i)
  (fun x hx e=>ex x (b.uCTO81F T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg81F f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg81F f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI81F w T i
 rw[m]
 omega
end
section
def uARL81F(M:Finset L):Prop:=
 RangeH7481F (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf81F(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:AccountH7481F D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.uARL81F M/\5*(b.boxH7481F M).W<b.u8g81F M i+5*(8600*l+20000*Df D t+2814*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls81F (a:=(S i).natDegree) ps wf (aGG D) (by have z:D.n0+D.n1+D.n3<=24100:=(by exact_mod_cast pay.base.2.1);omega) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.uDHs81F (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def capH7481F(q:ℕ):aax:=
 ⟨true,969,10666667810,129,129,427717,9959774840,(if q=1 then 20624345498 else 36269893160),0,0⟩
theorem uBkc81F{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+2500*z0.card+6000*z1.card<=11100*1476421+315000000)
 (k0:∀i∈z0,8600<=v i)(k1:∀i∈z1,5100<=v i)(k2:∀i:I,i∉z0->i∉z1->11100<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5550:ℤ)*((T.card:ℤ)-1476421)<=315000000:=by
 have lb (i:I):11100<=v i+(if i∈z0 then 2500 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2500 else 0)<=2500*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2500 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem payH7481F{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.uARL81F M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=15751)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*410000000)
 (wt:tG Q wY<=(b.boxH7481F M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,8600<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,5100<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->11100<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (uBYN81F ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+2500*z0.card+6000*(ugf D t).card<=11100*1476421+315000000:=by
  rw[z0c]
  change tG Q wY<=uug81F _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 5550 15751 (q*410000000) 21500000000 315000000
   (capH7481F q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>uBkc81F (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns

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
def uug81G(F n j r reg n3:ℕ):ℕ:=
 (7831767365*1000000000000+1129067*F+3242421682000000*n+
  11981395249000000*j+356651363000000*r-
  507233680000000*reg-1042656532000000*n3)/1000000000000
def uAAW81G(F n j r reg n3:ℕ):Box:=⟨1048575,uug81G F n j r reg n3,17722,410000000,by decide⟩
structure RangeH7481G (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:10*reg+21*n3<=21240000
 joint1:j<=n1
 defic:uug81G F n j r reg n3+3000*n+6000*(n1-j)<=12500*1476421+315000000
theorem uBYN81G{F n j r k reg n3 n1:ℕ}(h:RangeH7481G F n j r k reg n3 n1):uug81G F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhw81G(F n j r reg n3:ℕ)(h56:10*reg+21*n3<=21240000):
 let L:=uug81G F n j r reg n3
 1000000000000*L+507233680000000*reg+1042656532000000*n3 <=
   7831767365*1000000000000+1129067*F+3242421682000000*n+
   11981395249000000*j+356651363000000*r /\
 7831767365*1000000000000+1129067*F+3242421682000000*n+
   11981395249000000*j+356651363000000*r <
   1000000000000*(L+1)+507233680000000*reg+1042656532000000*n3:=by
 dsimp only
 set S:=7831767365*1000000000000+1129067*F+3242421682000000*n+
   11981395249000000*j+356651363000000*r
 have hs:507233680000000*reg+1042656532000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-507233680000000*reg-1042656532000000*n3+507233680000000*reg+1042656532000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-507233680000000*reg-1042656532000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-507233680000000*reg-1042656532000000*n3) (b:=1000000000000) (by decide)
 unfold uug81G
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHW81G{F n j r k reg n3 n1:ℕ}(h:RangeH7481G F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw81G F n j r reg n3 many).2
 omega
theorem uCC981G{F n j r k reg n3 n1 A:ℕ}(h:RangeH7481G F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    75858688332501937500000*(n1-j)+
    (3*(410000000+1)*106617262500000+2500000*12499*12500*12501)*reg+
    (3*(410000000+1)*154054000000000+2500000*18399*18400*18401)*n3 <=
    3*(410000000+1)*100050*F+
    2500000*((3*(410000000+1)*9500*9501-9499*9500*9501)*n+
             (3*(410000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 3555 (uug81G F n j r reg n3+410000000*r+17722*k) 1048575)<
 Fintype.card (Col (uAAW81G F n j r reg n3)):=by
 have c:=a2m (uAAW81G F n j r reg n3)
 simp only[uAAW81G] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=uAhw81G F n j r reg n3 h56
 have auZ:1048575*3555<=uug81G F n j r reg n3+410000000*r+17722*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 3555 (uug81G F n j r reg n3+410000000*r+17722*k) 1048575 auZ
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
theorem uBls81G{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:uAZP81G ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)(small81:v<=24100)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+32500*1476421+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+32500*(l+j))(degree:db<=g+a):
 RangeH7481G F n j db (db+dt+ix) reg v m /\
 5*uug81G F n j db reg v<E+5*(9500*l+20000*j+3555*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:10*reg+21*v<=21240000:=by clear*-shape small81;omega
 obtain⟨hlo,_⟩:=uAhw81G F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug81G F n j db reg v:ℤ)+507233680000000*reg+1042656532000000*v <=
   7831767365*1000000000000+1129067*F+3242421682000000*n+
   11981395249000000*j+356651363000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uug81G F n j db reg v:ℤ)+3000*n+6000*((m-j:ℕ):ℤ)<=12500*1476421+315000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+32500*1476421+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+32500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uug81G F n j db reg v:ℤ)<E+5*(9500*l+20000*j+3555*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def uACR81G(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def triple81G (D:kA) : Finset (Option L) :=
 (ME.UM.uko D).image (fun i=>some (x i))
theorem triple81G_iff {i:I}:some (x i)∈triple81G D ↔ D.k i=3:=by
 constructor
 ·intro h
  obtain⟨j,hj,he⟩:=Finset.mem_image.mp h
  have:=aer (Option.some.inj he)
  subst j
  exact(Finset.mem_filter.mp hj).2
 ·intro h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
def reduction81G(D:kA)(v:Option L):ℕ :=8000+(if v∈triple81G D then 0 else 0)
def u0l81G(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if uACR81G D v k/\10000+reduction81G D v<=a.d.wt k then a.d.wt k-reduction81G D v else a.d.wt k
def urC81G(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,u0l81G a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold u0l81G reduction81G
  split_ifs<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem uA8d81G(D:kA)(v:Option L)(k:List L):
 (a.urC81G D v).d.wt k<=a.d.wt k:=by
 change u0l81G a D v k<=a.d.wt k
 unfold u0l81G
 split<;>omega
theorem uCW681G(D:kA)(v:Option L)(k:List L):
 (a.urC81G D v).UD k<=a.UD k:=by
 have h:=a.uA8d81G D v k
 unfold UD scale
 omega
theorem uBP281G(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.urC81G D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.uCW681G D v k
theorem uAVS81G{i:I}(hi:D.k i=2){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+8000<=t):
 (a.urC81G D (some (x i))).UD [y D i]=scale (t-8000):=by
 have h:uACR81G D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inl hi⟩
 change scale (u0l81G a D (some (x i)) [y D i])=_
 rw[u0l81G,reduction81G,if_neg (show some (x i)∉triple81G D from fun h=>by have h3:=triple81G_iff.mp h;omega),Nat.add_zero,hw,ite_eq_left ⟨h,ht⟩]
theorem uAVT81G{i:I}(hi:D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+(8000+0)<=t):
 (a.urC81G D (some (x i))).UD [y D i]=scale (t-(8000+0)):=by
 have h:uACR81G D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inl hi)⟩
 change scale (u0l81G a D (some (x i)) [y D i])=_
 rw[u0l81G,reduction81G,if_pos (triple81G_iff.mpr hi),hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t81G{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.urC81G D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-8000):=by
 have h:uACR81G D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l81G a D (some (x i)) [y D i])=_
 rw[u0l81G,reduction81G,if_neg (show some (x i)∉triple81G D from fun h=>by have h3:=triple81G_iff.mp h;omega),Nat.add_zero,ite_eq_left ⟨h,by omega⟩]
theorem oneH7481G(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.urC81G D v).UD k) 410000000))<=3*(410000000+1)*100050*(a.d.wt k)^2:=by
 exact((a.urC81G D v).bcV 410000000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d81G D v k) _))
theorem allH7481G(D:kA)(v:Option L) :
 2500000*(6*(a.urC81G D v).uf3 410000000)<=3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7481G D v hj
theorem uDP381G(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.urC81G D v).UD k=12500):
 2500000*(6*(a.urC81G D v).uf3 410000000)+
  (3*(410000000+1)*106617262500000+2500000*12499*12500*12501)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81G D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481G D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 12500 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB81G(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.urC81G D v).UD k=18400):
 2500000*(6*(a.urC81G D v).uf3 410000000)+
  (3*(410000000+1)*154054000000000+2500000*18399*18400*18401)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81G D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481G D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18400 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPv81G(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:42500<=a.d.wt [y D i]):
 2500000*(6*(a.urC81G D (some (x i))).uf3 410000000)+75858688332501937500000<=
  3*(410000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.urC81G D v).UD k) 410000000))+75858688332501937500000<=
      3*(410000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.urC81G D (some (x i))).UD [y D i]) 410000000))+_<=_
  rw[a.uA8t81G hi (by omega)]
  change 42500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-8000)=b-1600:=by change scale (a.d.wt k-8000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8500
  ·rw[heq]
   have ht:=uk8 6900 410000000 (by decide)
   rw[show (8500:ℕ)-1600=6900 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8501<=b by omega)
   rw[hq,show 8501+q-1600=6901+q by omega]
   have h1:=bEM (6901+q) 410000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81G D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7481G D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev dH7481G(v:Option L):KA:=(b.d v).urC81G D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def us581G(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.dH7481G z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 9500)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY81G(M:Finset L):
 ug2.aqR 410000000 (b.us581G f h u₀ u₁ M)=
   (∑v∈MA M,(b.dH7481G v).uf3 410000000)+
   Z₀.card*Fintype.card (aak 9500 410000000)+
   Df D t*Fintype.card (aak 20000 410000000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.us581G f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7481G x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us581G f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=9500:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.us581G f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.dH7481G x_1.val).UD x_2.val) 410000000))=
   ∑v∈MA M,(b.dH7481G v).uf3 410000000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.dH7481G v).uf3 410000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.dH7481G i.val).UD k) 410000000))
 rw[hL]
include w
theorem uDJ881G(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.dH7481G v).uf3 410000000))+
  (3*(410000000+1)*106617262500000+2500000*12499*12500*12501)*(regular D).card+
  (3*(410000000+1)*154054000000000+2500000*18399*18400*18401)*D.n3+
  75858688332501937500000*(ugf D t).card <=
  3*(410000000+1)*100050*b.ac8 M:=by
 let Creg:=3*(410000000+1)*106617262500000+2500000*12499*12500*12501
 let C3:=3*(410000000+1)*154054000000000+2500000*18399*18400*18401
 let C1:ℕ:=75858688332501937500000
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
 change 2500000*(6*(∑v∈MA M,(b.dH7481G v).uf3 410000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  obtain⟨hk,HW,_⟩:=(b.mark13Raw i ht).2 hi1
  have hw:42500<=(b.d (some (x i))).d.wt [y D i]:=by split at HW<;>omega
  exact(b.d _).uDPv81G D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).uDP381G D (some (x i)) mi mw ((b.d (some (x i))).uAVS81G (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).uDQB81G D (some (x i)) mi mw ((b.d (some (x i))).uAVT81G (D:=D) (i:=i) hk3 mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).allH7481G D v
theorem uC9J81G(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:RangeH7481G (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW81G (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.us581G f h u₀ u₁ M)+
  Fintype.card (auO 3555 (B.W+410000000*r.natDegree+17722*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC981G a (aGG D)
 dsimp only[uAAW81G]
 rw[b.uBVY81G,zn]
 have sv:=b.uDJ881G w cl kcap
 have htn:=uk8 9500 410000000 (by decide)
 have htj:=uk8 20000 410000000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 9500 410000000))+D.n0*((9500-1)*9500*(9500+1))=D.n0*(3*9500*(9500+1)*(410000000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 9500 410000000))+D.n0*((9500-1)*9500*(9500+1))
      = D.n0*(6*Fintype.card (aak 9500 410000000)+(9500-1)*9500*(9500+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(410000000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 410000000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO581G
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.us581G f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 12500:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS81G (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581G,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481G,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx81G
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us581G f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 18400:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVT81G (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581G,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481G,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp81G
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,6500<=k/\∃j,b.us581G f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.dH7481G (some (x i))).UD [y D i],by rw[dH7481G,KA.uA8t81G _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us581G,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh81G(i:I)(hi:i∈Z₀):
 ∃j,b.us581G f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 9500:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD81G(i:I)(hi:i∈Nq D t):
 ∃j,b.us581G f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g81G(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.dH7481G v).OT i
theorem uDHs81G(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.u8g81G M i+8000*good D P S t i Z₀+0*D.n3:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 8000 else 0)<=8000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 have sub3:∑v∈MA M,(if v∈KA.triple81G D then 0 else 0)<=0*D.n3:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  apply Nat.mul_le_mul_left
  refine (Finset.card_le_card (show _⊆KA.triple81G D from fun j hj=>(Finset.mem_filter.mp hj).2)).trans ?_
  refine Finset.card_image_le.trans ?_
  unfold uko kA.n3
  apply Finset.card_le_card
  intro j hj
  have h:=(Finset.mem_filter.mp hj).2
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  omega
 rw[Nat.add_assoc]
 refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add sub sub3) _)
 rw[<-Finset.sum_add_distrib]
 unfold acw u8g81G
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.uACR81G D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.uACR81G D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
 have lim:KA.reduction81G D v*Uv.card<=(if v∈V then 8000 else 0)+(if v∈KA.triple81G D then 0 else 0):=by
  unfold KA.reduction81G
  by_cases nh:v∈V
  ·rw[if_pos nh]
   exact (Nat.mul_le_mul_left _ count).trans (le_of_eq (Nat.mul_one _))
  ·rw[if_neg nh]
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[KA.points,KA.points,mul_comm (KA.reduction81G D v),<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.u0l81G d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.u0l81G
 by_cases sc:d.af0 i k<;>by_cases goal:KA.uACR81G D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5k81G(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.dH7481G none).ugd i
 | some v=>(b.dH7481G (some v)).ugd i+ukJ T 9500 v+ukJ (Nq D t) 20000 v
theorem uCTO81G(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.u5k81G T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7481G (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k81G,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem uBTF81G(M:Finset L)
 (h:RangeH7481G (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=uCHW81G h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjI81G(T:Finset I)(i:K):
 b.u8g81G M i+5*(9500*T.card+20000*Df D t)<=
  5*(b.u5k81G T i none+∑v∈M,b.u5k81G T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.dH7481G v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.dH7481G v).ugd i)] at z
 change b.u8g81G M i<=_ at z
 simp only[u5k81G,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.dH7481G none).ugd i+
   ((∑v∈M,(b.dH7481G (some v)).ugd i)+9500*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev boxH7481G(M:Finset L):=uAAW81G (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem uBAg81G
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.us581G f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.u5k81G T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7481G v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.dH7481G v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k81G,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.uBP281G _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7481G (some (x m))).ugd i=0:=by
    apply KA.uBP281G
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP81G(N:aJY L (b.boxH7481G M))(m:N.m=3555)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7481G M)->L}
 (check:aq9 (b.us581G f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7481G M).W<b.u8g81G M i+5*(9500*T.card+20000*Df D t+3555*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.u5k81G T i)
  (fun x hx e=>ex x (b.uCTO81G T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg81G f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg81G f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI81G w T i
 rw[m]
 omega
end
section
def uARL81G(M:Finset L):Prop:=
 RangeH7481G (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf81G(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:AccountH7481G D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.uARL81G M/\5*(b.boxH7481G M).W<b.u8g81G M i+5*(9500*l+20000*Df D t+3555*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls81G (a:=(S i).natDegree) ps wf (aGG D) (by have z:D.n0+D.n1+D.n3<=24100:=(by exact_mod_cast pay.base.2.1);omega) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.uDHs81G (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def capH7481G(q:ℕ):aax:=
 ⟨true,969,10043796697,137,130,427716,9959798121,(if q=1 then 20001497666 else 35024185855),0,0⟩
theorem uBkc81G{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+3000*z0.card+6000*z1.card<=12500*1476421+315000000)
 (k0:∀i∈z0,9500<=v i)(k1:∀i∈z1,6500<=v i)(k2:∀i:I,i∉z0->i∉z1->12500<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6250:ℤ)*((T.card:ℤ)-1476421)<=315000000:=by
 have lb (i:I):12500<=v i+(if i∈z0 then 3000 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 3000 else 0)<=3000*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 3000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem payH7481G{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.uARL81G M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=17722)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*410000000)
 (wt:tG Q wY<=(b.boxH7481G M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,9500<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6500<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->12500<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (uBYN81G ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+3000*z0.card+6000*(ugf D t).card<=12500*1476421+315000000:=by
  rw[z0c]
  change tG Q wY<=uug81G _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 6250 17722 (q*410000000) 21500000000 315000000
   (capH7481G q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>uBkc81G (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns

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
def uug81H(F n j r reg n3:ℕ):ℕ:=
 (7831762821*1000000000000+1129066*F+3986975908000000*n+
  11981387016000000*j+74911919000000*r-
  507233331000000*reg-1042655815000000*n3)/1000000000000
def uAAW81H(F n j r reg n3:ℕ):Box:=⟨1048575,uug81H F n j r reg n3,17722,410000000,by decide⟩
structure RangeH7481H (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:10*reg+21*n3<=21240000
 joint1:j<=n1
 defic:uug81H F n j r reg n3+1700*n+6000*(n1-j)<=12500*1476421+315000000
theorem uBYN81H{F n j r k reg n3 n1:ℕ}(h:RangeH7481H F n j r k reg n3 n1):uug81H F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhw81H(F n j r reg n3:ℕ)(h56:10*reg+21*n3<=21240000):
 let L:=uug81H F n j r reg n3
 1000000000000*L+507233331000000*reg+1042655815000000*n3 <=
   7831762821*1000000000000+1129066*F+3986975908000000*n+
   11981387016000000*j+74911919000000*r /\
 7831762821*1000000000000+1129066*F+3986975908000000*n+
   11981387016000000*j+74911919000000*r <
   1000000000000*(L+1)+507233331000000*reg+1042655815000000*n3:=by
 dsimp only
 set S:=7831762821*1000000000000+1129066*F+3986975908000000*n+
   11981387016000000*j+74911919000000*r
 have hs:507233331000000*reg+1042655815000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-507233331000000*reg-1042655815000000*n3+507233331000000*reg+1042655815000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-507233331000000*reg-1042655815000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-507233331000000*reg-1042655815000000*n3) (b:=1000000000000) (by decide)
 unfold uug81H
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHW81H{F n j r k reg n3 n1:ℕ}(h:RangeH7481H F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw81H F n j r reg n3 many).2
 omega
theorem uCC981H{F n j r k reg n3 n1 A:ℕ}(h:RangeH7481H F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    75858688332501937500000*(n1-j)+
    (3*(410000000+1)*106617262500000+2500000*12499*12500*12501)*reg+
    (3*(410000000+1)*154054000000000+2500000*18399*18400*18401)*n3 <=
    3*(410000000+1)*100050*F+
    2500000*((3*(410000000+1)*10800*10801-10799*10800*10801)*n+
             (3*(410000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 1629 (uug81H F n j r reg n3+410000000*r+17722*k) 1048575)<
 Fintype.card (Col (uAAW81H F n j r reg n3)):=by
 have c:=a2m (uAAW81H F n j r reg n3)
 simp only[uAAW81H] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=uAhw81H F n j r reg n3 h56
 have auZ:1048575*1629<=uug81H F n j r reg n3+410000000*r+17722*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 1629 (uug81H F n j r reg n3+410000000*r+17722*k) 1048575 auZ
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
theorem uBls81H{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:uAZP81H ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)(small81:v<=24100)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+32500*1476421+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+32500*(l+j))(degree:db<=g+a):
 RangeH7481H F n j db (db+dt+ix) reg v m /\
 5*uug81H F n j db reg v<E+5*(10800*l+20000*j+1629*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:10*reg+21*v<=21240000:=by clear*-shape small81;omega
 obtain⟨hlo,_⟩:=uAhw81H F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug81H F n j db reg v:ℤ)+507233331000000*reg+1042655815000000*v <=
   7831762821*1000000000000+1129066*F+3986975908000000*n+
   11981387016000000*j+74911919000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uug81H F n j db reg v:ℤ)+1700*n+6000*((m-j:ℕ):ℤ)<=12500*1476421+315000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+32500*1476421+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+32500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uug81H F n j db reg v:ℤ)<E+5*(10800*l+20000*j+1629*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def uACR81H(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def triple81H (D:kA) : Finset (Option L) :=
 (ME.UM.uko D).image (fun i=>some (x i))
theorem triple81H_iff {i:I}:some (x i)∈triple81H D ↔ D.k i=3:=by
 constructor
 ·intro h
  obtain⟨j,hj,he⟩:=Finset.mem_image.mp h
  have:=aer (Option.some.inj he)
  subst j
  exact(Finset.mem_filter.mp hj).2
 ·intro h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
def reduction81H(D:kA)(v:Option L):ℕ :=8000+(if v∈triple81H D then 0 else 0)
def u0l81H(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if uACR81H D v k/\10000+reduction81H D v<=a.d.wt k then a.d.wt k-reduction81H D v else a.d.wt k
def urC81H(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,u0l81H a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold u0l81H reduction81H
  split_ifs<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem uA8d81H(D:kA)(v:Option L)(k:List L):
 (a.urC81H D v).d.wt k<=a.d.wt k:=by
 change u0l81H a D v k<=a.d.wt k
 unfold u0l81H
 split<;>omega
theorem uCW681H(D:kA)(v:Option L)(k:List L):
 (a.urC81H D v).UD k<=a.UD k:=by
 have h:=a.uA8d81H D v k
 unfold UD scale
 omega
theorem uBP281H(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.urC81H D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.uCW681H D v k
theorem uAVS81H{i:I}(hi:D.k i=2){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+8000<=t):
 (a.urC81H D (some (x i))).UD [y D i]=scale (t-8000):=by
 have h:uACR81H D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inl hi⟩
 change scale (u0l81H a D (some (x i)) [y D i])=_
 rw[u0l81H,reduction81H,if_neg (show some (x i)∉triple81H D from fun h=>by have h3:=triple81H_iff.mp h;omega),Nat.add_zero,hw,ite_eq_left ⟨h,ht⟩]
theorem uAVT81H{i:I}(hi:D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+(8000+0)<=t):
 (a.urC81H D (some (x i))).UD [y D i]=scale (t-(8000+0)):=by
 have h:uACR81H D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inl hi)⟩
 change scale (u0l81H a D (some (x i)) [y D i])=_
 rw[u0l81H,reduction81H,if_pos (triple81H_iff.mpr hi),hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t81H{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.urC81H D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-8000):=by
 have h:uACR81H D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l81H a D (some (x i)) [y D i])=_
 rw[u0l81H,reduction81H,if_neg (show some (x i)∉triple81H D from fun h=>by have h3:=triple81H_iff.mp h;omega),Nat.add_zero,ite_eq_left ⟨h,by omega⟩]
theorem oneH7481H(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.urC81H D v).UD k) 410000000))<=3*(410000000+1)*100050*(a.d.wt k)^2:=by
 exact((a.urC81H D v).bcV 410000000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d81H D v k) _))
theorem allH7481H(D:kA)(v:Option L) :
 2500000*(6*(a.urC81H D v).uf3 410000000)<=3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7481H D v hj
theorem uDP381H(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.urC81H D v).UD k=12500):
 2500000*(6*(a.urC81H D v).uf3 410000000)+
  (3*(410000000+1)*106617262500000+2500000*12499*12500*12501)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81H D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481H D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 12500 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB81H(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.urC81H D v).UD k=18400):
 2500000*(6*(a.urC81H D v).uf3 410000000)+
  (3*(410000000+1)*154054000000000+2500000*18399*18400*18401)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81H D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481H D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18400 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPv81H(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:42500<=a.d.wt [y D i]):
 2500000*(6*(a.urC81H D (some (x i))).uf3 410000000)+75858688332501937500000<=
  3*(410000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.urC81H D v).UD k) 410000000))+75858688332501937500000<=
      3*(410000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.urC81H D (some (x i))).UD [y D i]) 410000000))+_<=_
  rw[a.uA8t81H hi (by omega)]
  change 42500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-8000)=b-1600:=by change scale (a.d.wt k-8000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8500
  ·rw[heq]
   have ht:=uk8 6900 410000000 (by decide)
   rw[show (8500:ℕ)-1600=6900 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8501<=b by omega)
   rw[hq,show 8501+q-1600=6901+q by omega]
   have h1:=bEM (6901+q) 410000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81H D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7481H D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev dH7481H(v:Option L):KA:=(b.d v).urC81H D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def us581H(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.dH7481H z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10800)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY81H(M:Finset L):
 ug2.aqR 410000000 (b.us581H f h u₀ u₁ M)=
   (∑v∈MA M,(b.dH7481H v).uf3 410000000)+
   Z₀.card*Fintype.card (aak 10800 410000000)+
   Df D t*Fintype.card (aak 20000 410000000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.us581H f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7481H x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us581H f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10800:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.us581H f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.dH7481H x_1.val).UD x_2.val) 410000000))=
   ∑v∈MA M,(b.dH7481H v).uf3 410000000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.dH7481H v).uf3 410000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.dH7481H i.val).UD k) 410000000))
 rw[hL]
include w
theorem uDJ881H(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.dH7481H v).uf3 410000000))+
  (3*(410000000+1)*106617262500000+2500000*12499*12500*12501)*(regular D).card+
  (3*(410000000+1)*154054000000000+2500000*18399*18400*18401)*D.n3+
  75858688332501937500000*(ugf D t).card <=
  3*(410000000+1)*100050*b.ac8 M:=by
 let Creg:=3*(410000000+1)*106617262500000+2500000*12499*12500*12501
 let C3:=3*(410000000+1)*154054000000000+2500000*18399*18400*18401
 let C1:ℕ:=75858688332501937500000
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
 change 2500000*(6*(∑v∈MA M,(b.dH7481H v).uf3 410000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  obtain⟨hk,HW,_⟩:=(b.mark13Raw i ht).2 hi1
  have hw:42500<=(b.d (some (x i))).d.wt [y D i]:=by split at HW<;>omega
  exact(b.d _).uDPv81H D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).uDP381H D (some (x i)) mi mw ((b.d (some (x i))).uAVS81H (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).uDQB81H D (some (x i)) mi mw ((b.d (some (x i))).uAVT81H (D:=D) (i:=i) hk3 mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).allH7481H D v
theorem uC9J81H(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:RangeH7481H (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW81H (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.us581H f h u₀ u₁ M)+
  Fintype.card (auO 1629 (B.W+410000000*r.natDegree+17722*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC981H a (aGG D)
 dsimp only[uAAW81H]
 rw[b.uBVY81H,zn]
 have sv:=b.uDJ881H w cl kcap
 have htn:=uk8 10800 410000000 (by decide)
 have htj:=uk8 20000 410000000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 10800 410000000))+D.n0*((10800-1)*10800*(10800+1))=D.n0*(3*10800*(10800+1)*(410000000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 10800 410000000))+D.n0*((10800-1)*10800*(10800+1))
      = D.n0*(6*Fintype.card (aak 10800 410000000)+(10800-1)*10800*(10800+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(410000000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 410000000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO581H
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.us581H f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 12500:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS81H (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581H,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481H,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx81H
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us581H f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 18400:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVT81H (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581H,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481H,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp81H
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,6500<=k/\∃j,b.us581H f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.dH7481H (some (x i))).UD [y D i],by rw[dH7481H,KA.uA8t81H _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us581H,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh81H(i:I)(hi:i∈Z₀):
 ∃j,b.us581H f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 10800:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD81H(i:I)(hi:i∈Nq D t):
 ∃j,b.us581H f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g81H(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.dH7481H v).OT i
theorem uDHs81H(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.u8g81H M i+8000*good D P S t i Z₀+0*D.n3:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 8000 else 0)<=8000*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 have sub3:∑v∈MA M,(if v∈KA.triple81H D then 0 else 0)<=0*D.n3:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  apply Nat.mul_le_mul_left
  refine (Finset.card_le_card (show _⊆KA.triple81H D from fun j hj=>(Finset.mem_filter.mp hj).2)).trans ?_
  refine Finset.card_image_le.trans ?_
  unfold uko kA.n3
  apply Finset.card_le_card
  intro j hj
  have h:=(Finset.mem_filter.mp hj).2
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  omega
 rw[Nat.add_assoc]
 refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add sub sub3) _)
 rw[<-Finset.sum_add_distrib]
 unfold acw u8g81H
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.uACR81H D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.uACR81H D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
 have lim:KA.reduction81H D v*Uv.card<=(if v∈V then 8000 else 0)+(if v∈KA.triple81H D then 0 else 0):=by
  unfold KA.reduction81H
  by_cases nh:v∈V
  ·rw[if_pos nh]
   exact (Nat.mul_le_mul_left _ count).trans (le_of_eq (Nat.mul_one _))
  ·rw[if_neg nh]
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[KA.points,KA.points,mul_comm (KA.reduction81H D v),<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.u0l81H d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.u0l81H
 by_cases sc:d.af0 i k<;>by_cases goal:KA.uACR81H D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5k81H(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.dH7481H none).ugd i
 | some v=>(b.dH7481H (some v)).ugd i+ukJ T 10800 v+ukJ (Nq D t) 20000 v
theorem uCTO81H(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.u5k81H T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7481H (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k81H,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem uBTF81H(M:Finset L)
 (h:RangeH7481H (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=uCHW81H h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjI81H(T:Finset I)(i:K):
 b.u8g81H M i+5*(10800*T.card+20000*Df D t)<=
  5*(b.u5k81H T i none+∑v∈M,b.u5k81H T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.dH7481H v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.dH7481H v).ugd i)] at z
 change b.u8g81H M i<=_ at z
 simp only[u5k81H,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.dH7481H none).ugd i+
   ((∑v∈M,(b.dH7481H (some v)).ugd i)+10800*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev boxH7481H(M:Finset L):=uAAW81H (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem uBAg81H
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.us581H f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.u5k81H T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7481H v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.dH7481H v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k81H,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.uBP281H _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7481H (some (x m))).ugd i=0:=by
    apply KA.uBP281H
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP81H(N:aJY L (b.boxH7481H M))(m:N.m=1629)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7481H M)->L}
 (check:aq9 (b.us581H f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7481H M).W<b.u8g81H M i+5*(10800*T.card+20000*Df D t+1629*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.u5k81H T i)
  (fun x hx e=>ex x (b.uCTO81H T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg81H f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg81H f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI81H w T i
 rw[m]
 omega
end
section
def uARL81H(M:Finset L):Prop:=
 RangeH7481H (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf81H(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:AccountH7481H D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.uARL81H M/\5*(b.boxH7481H M).W<b.u8g81H M i+5*(10800*l+20000*Df D t+1629*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls81H (a:=(S i).natDegree) ps wf (aGG D) (by have z:D.n0+D.n1+D.n3<=24100:=(by exact_mod_cast pay.base.2.1);omega) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.uDHs81H (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def capH7481H(q:ℕ):aax:=
 ⟨true,969,10043796697,137,130,427716,9959798121,(if q=1 then 20001497666 else 35024185855),0,0⟩
theorem uBkc81H{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+1700*z0.card+6000*z1.card<=12500*1476421+315000000)
 (k0:∀i∈z0,10800<=v i)(k1:∀i∈z1,6500<=v i)(k2:∀i:I,i∉z0->i∉z1->12500<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6250:ℤ)*((T.card:ℤ)-1476421)<=315000000:=by
 have lb (i:I):12500<=v i+(if i∈z0 then 1700 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 1700 else 0)<=1700*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 1700 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem payH7481H{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.uARL81H M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=17722)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*410000000)
 (wt:tG Q wY<=(b.boxH7481H M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10800<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6500<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->12500<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (uBYN81H ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+1700*z0.card+6000*(ugf D t).card<=12500*1476421+315000000:=by
  rw[z0c]
  change tG Q wY<=uug81H _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 6250 17722 (q*410000000) 21500000000 315000000
   (capH7481H q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>uBkc81H (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns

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
def uug81I(F n j r reg n3:ℕ):ℕ:=
 (8663516733*1000000000000+1085931*F+2976349921000000*n+
  11329623185000000*j+55000000*r-
  335904241000000*reg-1196847054000000*n3)/1000000000000
def uAAW81I(F n j r reg n3:ℕ):Box:=⟨1048575,uug81I F n j r reg n3,18426,410000000,by decide⟩
structure RangeH7481I (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:10*reg+21*n3<=21240000
 joint1:j<=n1
 defic:uug81I F n j r reg n3+3400*n+6000*(n1-j)<=13000*1476421+315000000
theorem uBYN81I{F n j r k reg n3 n1:ℕ}(h:RangeH7481I F n j r k reg n3 n1):uug81I F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem uAhw81I(F n j r reg n3:ℕ)(h56:10*reg+21*n3<=21240000):
 let L:=uug81I F n j r reg n3
 1000000000000*L+335904241000000*reg+1196847054000000*n3 <=
   8663516733*1000000000000+1085931*F+2976349921000000*n+
   11329623185000000*j+55000000*r /\
 8663516733*1000000000000+1085931*F+2976349921000000*n+
   11329623185000000*j+55000000*r <
   1000000000000*(L+1)+335904241000000*reg+1196847054000000*n3:=by
 dsimp only
 set S:=8663516733*1000000000000+1085931*F+2976349921000000*n+
   11329623185000000*j+55000000*r
 have hs:335904241000000*reg+1196847054000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-335904241000000*reg-1196847054000000*n3+335904241000000*reg+1196847054000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-335904241000000*reg-1196847054000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-335904241000000*reg-1196847054000000*n3) (b:=1000000000000) (by decide)
 unfold uug81I
 constructor<;>linarith only[eq,hd1,hd2]
theorem uCHW81I{F n j r k reg n3 n1:ℕ}(h:RangeH7481I F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw81I F n j r reg n3 many).2
 omega
theorem uCC981I{F n j r k reg n3 n1 A:ℕ}(h:RangeH7481I F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    53871092566371937500000*(n1-j)+
    (3*(410000000+1)*74741012500000+2500000*12999*13000*13001)*reg+
    (3*(410000000+1)*154054000000000+2500000*18399*18400*18401)*n3 <=
    3*(410000000+1)*100050*F+
    2500000*((3*(410000000+1)*9600*9601-9599*9600*9601)*n+
             (3*(410000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 1 (uug81I F n j r reg n3+410000000*r+18426*k) 1048575)<
 Fintype.card (Col (uAAW81I F n j r reg n3)):=by
 have c:=a2m (uAAW81I F n j r reg n3)
 simp only[uAAW81I] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=uAhw81I F n j r reg n3 h56
 have auZ:1048575*1<=uug81I F n j r reg n3+410000000*r+18426*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 1 (uug81I F n j r reg n3+410000000*r+18426*k) 1048575 auZ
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
theorem uBls81I{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:uAZP81I ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)(small81:v<=24100)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+35000*1476421+7000*v <=
    E+10000*(4*db+du+4*dt+q+h)+35000*(l+j))(degree:db<=g+a):
 RangeH7481I F n j db (db+dt+ix) reg v m /\
 5*uug81I F n j db reg v<E+5*(9600*l+20000*j+1*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:10*reg+21*v<=21240000:=by clear*-shape small81;omega
 obtain⟨hlo,_⟩:=uAhw81I F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug81I F n j db reg v:ℤ)+335904241000000*reg+1196847054000000*v <=
   8663516733*1000000000000+1085931*F+2976349921000000*n+
   11329623185000000*j+55000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(uug81I F n j db reg v:ℤ)+3400*n+6000*((m-j:ℕ):ℤ)<=13000*1476421+315000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+35000*1476421+7000*v <=
     E+10000*(4*db+du+4*dt+q+h)+35000*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uug81I F n j db reg v:ℤ)<E+5*(9600*l+20000*j+1*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def uACR81I(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def triple81I (D:kA) : Finset (Option L) :=
 (ME.UM.uko D).image (fun i=>some (x i))
theorem triple81I_iff {i:I}:some (x i)∈triple81I D ↔ D.k i=3:=by
 constructor
 ·intro h
  obtain⟨j,hj,he⟩:=Finset.mem_image.mp h
  have:=aer (Option.some.inj he)
  subst j
  exact(Finset.mem_filter.mp hj).2
 ·intro h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
def reduction81I(D:kA)(v:Option L):ℕ :=5500+(if v∈triple81I D then 2500 else 0)
def u0l81I(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if uACR81I D v k/\10000+reduction81I D v<=a.d.wt k then a.d.wt k-reduction81I D v else a.d.wt k
def urC81I(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,u0l81I a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold u0l81I reduction81I
  split_ifs<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem uA8d81I(D:kA)(v:Option L)(k:List L):
 (a.urC81I D v).d.wt k<=a.d.wt k:=by
 change u0l81I a D v k<=a.d.wt k
 unfold u0l81I
 split<;>omega
theorem uCW681I(D:kA)(v:Option L)(k:List L):
 (a.urC81I D v).UD k<=a.UD k:=by
 have h:=a.uA8d81I D v k
 unfold UD scale
 omega
theorem uBP281I(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.urC81I D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.uCW681I D v k
theorem uAVS81I{i:I}(hi:D.k i=2){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+5500<=t):
 (a.urC81I D (some (x i))).UD [y D i]=scale (t-5500):=by
 have h:uACR81I D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inl hi⟩
 change scale (u0l81I a D (some (x i)) [y D i])=_
 rw[u0l81I,reduction81I,if_neg (show some (x i)∉triple81I D from fun h=>by have h3:=triple81I_iff.mp h;omega),Nat.add_zero,hw,ite_eq_left ⟨h,ht⟩]
theorem uAVT81I{i:I}(hi:D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:10000+(5500+2500)<=t):
 (a.urC81I D (some (x i))).UD [y D i]=scale (t-(5500+2500)):=by
 have h:uACR81I D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inl hi)⟩
 change scale (u0l81I a D (some (x i)) [y D i])=_
 rw[u0l81I,reduction81I,if_pos (triple81I_iff.mpr hi),hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t81I{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.urC81I D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-5500):=by
 have h:uACR81I D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l81I a D (some (x i)) [y D i])=_
 rw[u0l81I,reduction81I,if_neg (show some (x i)∉triple81I D from fun h=>by have h3:=triple81I_iff.mp h;omega),Nat.add_zero,ite_eq_left ⟨h,by omega⟩]
theorem oneH7481I(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.urC81I D v).UD k) 410000000))<=3*(410000000+1)*100050*(a.d.wt k)^2:=by
 exact((a.urC81I D v).bcV 410000000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d81I D v k) _))
theorem allH7481I(D:kA)(v:Option L) :
 2500000*(6*(a.urC81I D v).uf3 410000000)<=3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7481I D v hj
theorem uDP381I(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.urC81I D v).UD k=13000):
 2500000*(6*(a.urC81I D v).uf3 410000000)+
  (3*(410000000+1)*74741012500000+2500000*12999*13000*13001)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81I D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481I D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 13000 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB81I(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.urC81I D v).UD k=18400):
 2500000*(6*(a.urC81I D v).uf3 410000000)+
  (3*(410000000+1)*154054000000000+2500000*18399*18400*18401)<=
  3*(410000000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81I D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7481I D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18400 410000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDPv81I(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:42500<=a.d.wt [y D i]):
 2500000*(6*(a.urC81I D (some (x i))).uf3 410000000)+53871092566371937500000<=
  3*(410000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.urC81I D v).UD k) 410000000))+53871092566371937500000<=
      3*(410000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.urC81I D (some (x i))).UD [y D i]) 410000000))+_<=_
  rw[a.uA8t81I hi (by omega)]
  change 42500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-5500)=b-1100:=by change scale (a.d.wt k-5500)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8500
  ·rw[heq]
   have ht:=uk8 7400 410000000 (by decide)
   rw[show (8500:ℕ)-1100=7400 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8501<=b by omega)
   rw[hq,show 8501+q-1100=7401+q by omega]
   have h1:=bEM (7401+q) 410000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.urC81I D v).UD j) 410000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7481I D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev dH7481I(v:Option L):KA:=(b.d v).urC81I D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def us581I(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.dH7481I z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 9600)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY81I(M:Finset L):
 ug2.aqR 410000000 (b.us581I f h u₀ u₁ M)=
   (∑v∈MA M,(b.dH7481I v).uf3 410000000)+
   Z₀.card*Fintype.card (aak 9600 410000000)+
   Df D t*Fintype.card (aak 20000 410000000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.us581I f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7481I x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us581I f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=9600:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.us581I f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.dH7481I x_1.val).UD x_2.val) 410000000))=
   ∑v∈MA M,(b.dH7481I v).uf3 410000000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.dH7481I v).uf3 410000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.dH7481I i.val).UD k) 410000000))
 rw[hL]
include w
theorem uDJ881I(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.dH7481I v).uf3 410000000))+
  (3*(410000000+1)*74741012500000+2500000*12999*13000*13001)*(regular D).card+
  (3*(410000000+1)*154054000000000+2500000*18399*18400*18401)*D.n3+
  53871092566371937500000*(ugf D t).card <=
  3*(410000000+1)*100050*b.ac8 M:=by
 let Creg:=3*(410000000+1)*74741012500000+2500000*12999*13000*13001
 let C3:=3*(410000000+1)*154054000000000+2500000*18399*18400*18401
 let C1:ℕ:=53871092566371937500000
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
 change 2500000*(6*(∑v∈MA M,(b.dH7481I v).uf3 410000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  obtain⟨hk,HW,_⟩:=(b.mark13Raw i ht).2 hi1
  have hw:42500<=(b.d (some (x i))).d.wt [y D i]:=by split at HW<;>omega
  exact(b.d _).uDPv81I D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).uDP381I D (some (x i)) mi mw ((b.d (some (x i))).uAVS81I (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).uDQB81I D (some (x i)) mi mw ((b.d (some (x i))).uAVT81I (D:=D) (i:=i) hk3 mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).allH7481I D v
theorem uC9J81I(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:RangeH7481I (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW81I (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.us581I f h u₀ u₁ M)+
  Fintype.card (auO 1 (B.W+410000000*r.natDegree+18426*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC981I a (aGG D)
 dsimp only[uAAW81I]
 rw[b.uBVY81I,zn]
 have sv:=b.uDJ881I w cl kcap
 have htn:=uk8 9600 410000000 (by decide)
 have htj:=uk8 20000 410000000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 9600 410000000))+D.n0*((9600-1)*9600*(9600+1))=D.n0*(3*9600*(9600+1)*(410000000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 9600 410000000))+D.n0*((9600-1)*9600*(9600+1))
      = D.n0*(6*Fintype.card (aak 9600 410000000)+(9600-1)*9600*(9600+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(410000000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 410000000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 410000000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO581I
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.us581I f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 13000:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS81I (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581I,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481I,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx81I
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us581I f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 18400:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVT81I (D:=D) (i:=i) (Finset.mem_filter.mp hi).2 E (by decide)
 simp only[us581I,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,dH7481I,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp81I
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,7000<=k/\∃j,b.us581I f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.dH7481I (some (x i))).UD [y D i],by rw[dH7481I,KA.uA8t81I _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us581I,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh81I(i:I)(hi:i∈Z₀):
 ∃j,b.us581I f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 9600:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD81I(i:I)(hi:i∈Nq D t):
 ∃j,b.us581I f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g81I(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.dH7481I v).OT i
theorem uDHs81I(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.u8g81I M i+5500*good D P S t i Z₀+2500*D.n3:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 5500 else 0)<=5500*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 have sub3:∑v∈MA M,(if v∈KA.triple81I D then 2500 else 0)<=2500*D.n3:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  apply Nat.mul_le_mul_left
  refine (Finset.card_le_card (show _⊆KA.triple81I D from fun j hj=>(Finset.mem_filter.mp hj).2)).trans ?_
  refine Finset.card_image_le.trans ?_
  unfold uko kA.n3
  apply Finset.card_le_card
  intro j hj
  have h:=(Finset.mem_filter.mp hj).2
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  omega
 rw[Nat.add_assoc]
 refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add sub sub3) _)
 rw[<-Finset.sum_add_distrib]
 unfold acw u8g81I
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.uACR81I D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.uACR81I D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
 have lim:KA.reduction81I D v*Uv.card<=(if v∈V then 5500 else 0)+(if v∈KA.triple81I D then 2500 else 0):=by
  unfold KA.reduction81I
  by_cases nh:v∈V
  ·rw[if_pos nh]
   exact (Nat.mul_le_mul_left _ count).trans (le_of_eq (Nat.mul_one _))
  ·rw[if_neg nh]
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[KA.points,KA.points,mul_comm (KA.reduction81I D v),<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.u0l81I d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.u0l81I
 by_cases sc:d.af0 i k<;>by_cases goal:KA.uACR81I D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5k81I(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.dH7481I none).ugd i
 | some v=>(b.dH7481I (some v)).ugd i+ukJ T 9600 v+ukJ (Nq D t) 20000 v
theorem uCTO81I(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.u5k81I T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7481I (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k81I,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem uBTF81I(M:Finset L)
 (h:RangeH7481I (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=uCHW81I h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem uBjI81I(T:Finset I)(i:K):
 b.u8g81I M i+5*(9600*T.card+20000*Df D t)<=
  5*(b.u5k81I T i none+∑v∈M,b.u5k81I T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.dH7481I v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.dH7481I v).ugd i)] at z
 change b.u8g81I M i<=_ at z
 simp only[u5k81I,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.dH7481I none).ugd i+
   ((∑v∈M,(b.dH7481I (some v)).ugd i)+9600*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev boxH7481I(M:Finset L):=uAAW81I (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem uBAg81I
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.us581I f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.u5k81I T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7481I v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.dH7481I v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k81I,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.uBP281I _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7481I (some (x m))).ugd i=0:=by
    apply KA.uBP281I
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP81I(N:aJY L (b.boxH7481I M))(m:N.m=1)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7481I M)->L}
 (check:aq9 (b.us581I f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7481I M).W<b.u8g81I M i+5*(9600*T.card+20000*Df D t+1*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.u5k81I T i)
  (fun x hx e=>ex x (b.uCTO81I T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg81I f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg81I f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI81I w T i
 rw[m]
 omega
end
section
def uARL81I(M:Finset L):Prop:=
 RangeH7481I (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf81I(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:AccountH7481I D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.uARL81I M/\5*(b.boxH7481I M).W<b.u8g81I M i+5*(9600*l+20000*Df D t+1*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls81I (a:=(S i).natDegree) ps wf (aGG D) (by have z:D.n0+D.n1+D.n3<=24100:=(by exact_mod_cast pay.base.2.1);omega) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.uDHs81I (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def capH7481I(q:ℕ):aax:=
 ⟨true,969,10043796697,137,130,427716,9959798121,(if q=1 then 20001497666 else 35024185855),0,0⟩
theorem uBkc81I{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+3400*z0.card+6000*z1.card<=13000*1476421+315000000)
 (k0:∀i∈z0,9600<=v i)(k1:∀i∈z1,7000<=v i)(k2:∀i:I,i∉z0->i∉z1->13000<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6500:ℤ)*((T.card:ℤ)-1476421)<=315000000:=by
 have lb (i:I):13000<=v i+(if i∈z0 then 3400 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 3400 else 0)<=3400*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 3400 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem payH7481I{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.uARL81I M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=18426)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*410000000)
 (wt:tG Q wY<=(b.boxH7481I M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,9600<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,7000<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->13000<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (uBYN81I ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+3400*z0.card+6000*(ugf D t).card<=13000*1476421+315000000:=by
  rw[z0c]
  change tG Q wY<=uug81I _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 6500 18426 (q*410000000) 21500000000 315000000
   (capH7481I q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>uBkc81I (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end ME.UM
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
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
def bnD(F n j r reg n3:ℕ):ℕ:=
 (7827612244*1000000000000+1133482*F+3803580880000000*n+
  12010229480000000*j+113348200000000*r-
  562552530000000*reg-1116791150000000*n3)/1000000000000
def cv3(F n j r reg n3:ℕ):Box:=⟨1048575,bnD F n j r reg n3,17653,364799000,by decide⟩
structure cbE (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 bnx:r<=k
 extra:k<=11798
 many:reg+n3<=2097152
 joint1:j<=n1
 defic:bnD F n j r reg n3+1950*n+6000*(n1-j)<=12450*1476421+305003550
theorem iZy{F n j r k reg n3 n1:ℕ}(h:cbE F n j r k reg n3 n1):bnD F n j r reg n3<=21500000000:=by
 have:=h.defic
 omega
private theorem iZl(F n j r reg n3:ℕ)(h56:reg+n3<=2097152):
 let L:=bnD F n j r reg n3
 1000000000000*L+562552530000000*reg+1116791150000000*n3 <=
   7827612244*1000000000000+1133482*F+3803580880000000*n+
   12010229480000000*j+113348200000000*r /\
 7827612244*1000000000000+1133482*F+3803580880000000*n+
   12010229480000000*j+113348200000000*r <
   1000000000000*(L+1)+562552530000000*reg+1116791150000000*n3:=by
 dsimp only
 set S:=7827612244*1000000000000+1133482*F+3803580880000000*n+
   12010229480000000*j+113348200000000*r
 have hs:562552530000000*reg+1116791150000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-562552530000000*reg-1116791150000000*n3+562552530000000*reg+1116791150000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-562552530000000*reg-1116791150000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-562552530000000*reg-1116791150000000*n3) (b:=1000000000000) (by decide)
 unfold bnD
 constructor<;>linarith only[eq,hd1,hd2]
theorem i0a{F n j r k reg n3 n1:ℕ}(h:cbE F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(iZl F n j r reg n3 many).2
 omega
theorem iZ4{F n j r k reg n3 n1 A:ℕ}(h:cbE F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    65757118046637787500000*(n1-j)+
    (3*(364799000+1)*109736137500000+2500000*12449*12450*12451)*reg+
    (3*(364799000+1)*158647875000000+2500000*18349*18350*18351)*n3 <=
    3*(364799000+1)*100050*F+
    2500000*((3*(364799000+1)*10500*10501-10499*10500*10501)*n+
             (3*(364799000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (auO 2000 (bnD F n j r reg n3+364799000*r+17653*k) 1048575)<
 Fintype.card (Col (cv3 F n j r reg n3)):=by
 have c:=a2m (cv3 F n j r reg n3)
 simp only[cv3] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain⟨_,hhi⟩:=iZl F n j r reg n3 h56
 have auZ:1048575*2000<=bnD F n j r reg n3+364799000*r+17653*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2000 (bnD F n j r reg n3+364799000*r+17653*k) 1048575 auZ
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
theorem iZW{w n m v db dt du ix back j l g reg a h q F E lI:ℕ}
 (ps:ezd ((w:ℤ)-5242874) n m v db dt du ix back j l g lI)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:139*db+187*dt+90*n+183*ix<=1640000)(few:n<=15000)
 (jt:j<=dt)(jm:j<=m)(sl:h<=4*ix)(gg:50*q+lI<=50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (a9t:10000*(w-1048574+4*(a+dt+ix))+32250*1476421+9500*v <=
    E+10000*(4*db+du+4*dt+q+h)+32250*(l+j))(degree:db<=g+a):
 cbE F n j db (db+dt+ix) reg v m /\
 5*bnD F n j db reg v<E+5*(10500*l+20000*j+2000*g):=by
 obtain⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=by clear*-shape;omega
 obtain⟨hlo,_⟩:=iZl F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear*-back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n <=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear*-wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(bnD F n j db reg v:ℤ)+562552530000000*reg+1116791150000000*v <=
   7827612244*1000000000000+1133482*F+3803580880000000*n+
   12010229480000000*j+113348200000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine⟨⟨few,by clear*-sm jt;omega,by clear*-sm;omega,by clear*-sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear*-jm;omega
  have hq0:(0:ℤ)<=q:=by positivity
  have hh0:(0:ℤ)<=h:=by positivity
  have:(bnD F n j db reg v:ℤ)+1950*n+6000*((m-j:ℕ):ℤ)<=12450*1476421+305003550:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+32250*1476421+9500*v <=
     E+10000*(4*db+du+4*dt+q+h)+32250*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear*-wf;omega
   have h1:=Int.ofNat_le.mpr a9t
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+lI<=50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(bnD F n j db reg v:ℤ)<E+5*(10500*l+20000*j+2000*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg lI]
  exact_mod_cast this
end
noncomputable section
namespace KA
def cv7(D:kA)(v:Option L)(k:List L):Prop:=
 ∃ i:I,v=some (x i)/\k=[y D i]/\(D.k i=2\/D.k i=3\/D.k i=1)
def bH6(a:KA)(D:kA)(v:Option L)(k:List L):ℕ:=
 if cv7 D v k/\18250<=a.d.wt k then a.d.wt k-8250 else a.d.wt k
def aZT(a:KA)(D:kA)(v:Option L):KA:=
 ⟨⟨a.d.keys,bH6 a D v,a.d.pos,by
  intro k hk
  have h:=a.d.unit k hk
  unfold bH6
  split<;>omega⟩,a.akD,a.word⟩
variable (a:KA)
theorem f3N(D:kA)(v:Option L)(k:List L):
 (a.aZT D v).d.wt k<=a.d.wt k:=by
 change bH6 a D v k<=a.d.wt k
 unfold bH6
 split<;>omega
theorem i0C(D:kA)(v:Option L)(k:List L):
 (a.aZT D v).UD k<=a.UD k:=by
 have h:=a.f3N D v k
 unfold UD scale
 omega
theorem f4d(D:kA)(v:Option L){i:K}(h:a.ugd i=0):
 (a.aZT D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.aGm i) fun k _=>a.i0C D v k
theorem dDZ{i:I}(hi:D.k i=2\/D.k i=3){t:ℕ}
 (hw:a.d.wt [y D i]=t)(ht:18250<=t):
 (a.aZT D (some (x i))).UD [y D i]=scale (t-8250):=by
 have h:cv7 D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (bH6 a D (some (x i)) [y D i])=_
 rw[bH6,hw,ite_eq_left ⟨h,ht⟩]
theorem f3R{i:I}(hi:D.k i=1)(hw:40500<=a.d.wt [y D i]) :
 (a.aZT D (some (x i))).UD [y D i]=scale (a.d.wt [y D i]-8250):=by
 have h:cv7 D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (bH6 a D (some (x i)) [y D i])=_
 rw[bH6,ite_eq_left ⟨h,by omega⟩]
theorem dyN(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (aak ((a.aZT D v).UD k) 364799000))<=3*(364799000+1)*100050*(a.d.wt k)^2:=by
 exact((a.aZT D v).bcV 364799000 hk).trans
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.f3N D v k) _))
theorem iDE(D:kA)(v:Option L) :
 2500000*(6*(a.aZT D v).uf3 364799000)<=3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.dyN D v hj
theorem i00(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=70500)(hm:(a.aZT D v).UD k=12450):
 2500000*(6*(a.aZT D v).uf3 364799000)+
  (3*(364799000+1)*109736137500000+2500000*12449*12450*12451)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.aZT D v).UD j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.dyN D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 12450 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem i08(D:kA)(v:Option L){k:List L}(hk:k∈a.d.keys)(hw:a.d.wt k=100000)(hm:(a.aZT D v).UD k=18350):
 2500000*(6*(a.aZT D v).uf3 364799000)+
  (3*(364799000+1)*158647875000000+2500000*18349*18350*18351)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.aZT D v).UD j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.dyN D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have htri:=uk8 18350 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem i04(D:kA){i:I}(hi:D.k i=1)(hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.aZT D (some (x i))).uf3 364799000)+65757118046637787500000<=
  3*(364799000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (aak ((a.aZT D v).UD k) 364799000))+65757118046637787500000<=
      3*(364799000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (aak ((a.aZT D (some (x i))).UD [y D i]) 364799000))+_<=_
  rw[a.f3R hi hw]
  change 40500<=a.d.wt k at hw
  obtain⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-8250)=b-1650:=by change scale (a.d.wt k-8250)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6450 364799000 (by decide)
   rw[show (8100:ℕ)-1650=6450 by decide]
   linarith only[ht]
  ·obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-1650=6451+q by omega]
   have h1:=bEM (6451+q) 364799000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 VU.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (aak ((a.aZT D v).UD j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.dyN D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end KA
namespace ME.UM
variable {M:Finset L}{Z₀:Finset I}(b:UM U D P S r t u g ix Z₀)
variable (w:atu M U D P S r t u g)
section
abbrev aO6(v:Option L):KA:=(b.d v).aZT D v
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
def a9I(M:Finset L):b.btt M->avg L:=
 Sum.elim (fun z=>(b.aO6 z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10500)
   (fun i=>ah9 (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem iZu(M:Finset L):
 ug2.aqR 364799000 (b.a9I f h u₀ u₁ M)=
   (∑v∈MA M,(b.aO6 v).uf3 364799000)+
   Z₀.card*Fintype.card (aak 10500 364799000)+
   Df D t*Fintype.card (aak 20000 364799000):=by
 rw[ug2.aqR,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:MA M)(y:(b.d x.val).d.keys),(b.a9I f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.aO6 x.val).UD y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.a9I f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10500:=fun _=>rfl
 have h3:∀(a:Nq D t),(b.a9I f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(Nq D t).card=Df D t:=rfl
 rw[hJ]
 have hL:(∑x_1:MA M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (aak ((b.aO6 x_1.val).UD x_2.val) 364799000))=
   ∑v∈MA M,(b.aO6 v).uf3 364799000:=by
  rw[<-Finset.sum_coe_sort (MA M) (fun v=>(b.aO6 v).uf3 364799000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (aak ((b.aO6 i.val).UD k) 364799000))
 rw[hL]
include w
theorem i0P(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3):
 2500000*(6*(∑v∈MA M,(b.aO6 v).uf3 364799000))+
  (3*(364799000+1)*109736137500000+2500000*12449*12450*12451)*(regular D).card+
  (3*(364799000+1)*158647875000000+2500000*18349*18350*18351)*D.n3+
  65757118046637787500000*(ugf D t).card <=
  3*(364799000+1)*100050*b.ac8 M:=by
 let Creg:=3*(364799000+1)*109736137500000+2500000*12449*12450*12451
 let C3:=3*(364799000+1)*158647875000000+2500000*18349*18350*18351
 let C1:ℕ:=65757118046637787500000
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
 change 2500000*(6*(∑v∈MA M,(b.aO6 v).uf3 364799000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[ac8,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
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
  exact(b.d _).i04 D hi1 hk hw
 rw[if_neg akD,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp ckf hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain⟨mi,mw,_⟩:=b.HO i hi
  exact(b.d (some (x i))).i00 D (some (x i)) mi mw ((b.d (some (x i))).dDZ (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain⟨mi,mw,_⟩:=(b.alK i (cl i (by clear*-hk3;omega))).1 hk3
   exact(b.d (some (x i))).i08 D (some (x i)) mi mw ((b.d (some (x i))).dDZ (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact(b.d v).iDE D v
theorem iZ0(cl:∀i,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0)(kcap:∀i,D.k i<=3)(zn:Z₀.card=D.n0)
 (a:cbE (b.ac8 M) D.n0 (Df D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=cv3 (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
 ug2.aqR B.T (b.a9I f h u₀ u₁ M)+
  Fintype.card (auO 2000 (B.W+364799000*r.natDegree+17653*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply iZ4 a (aGG D)
 dsimp only[cv3]
 rw[b.iZu,zn]
 have sv:=b.i0P w cl kcap
 have htn:=uk8 10500 364799000 (by decide)
 have htj:=uk8 20000 364799000 (by decide)
 have hn:6*(D.n0*Fintype.card (aak 10500 364799000))+D.n0*((10500-1)*10500*(10500+1))=D.n0*(3*10500*(10500+1)*(364799000+1)):=by
  calc 6*(D.n0*Fintype.card (aak 10500 364799000))+D.n0*((10500-1)*10500*(10500+1))
      = D.n0*(6*Fintype.card (aak 10500 364799000)+(10500-1)*10500*(10500+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(Df D t*Fintype.card (aak 20000 364799000))+Df D t*((20000-1)*20000*(20000+1))=Df D t*(3*20000*(20000+1)*(364799000+1)):=by
  calc 6*(Df D t*Fintype.card (aak 20000 364799000))+Df D t*((20000-1)*20000*(20000+1))
      = Df D t*(6*Fintype.card (aak 20000 364799000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-Df D t:=by have hc:=uv0 D t;clear*-hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem i0e
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈regular D):∃j,b.a9I f h u₀ u₁ M j=
 ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 12450:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=b.HO i hi
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).dDZ (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[a9I,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,aO6,mass,(m i hi).1,(m i hi).2]
 rfl
theorem i0q
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈uko D)(ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.a9I f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 18350:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨e,E,_⟩:=(b.alK i ht).1 (Finset.mem_filter.mp hi).2
 refine⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).dDZ (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[a9I,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,aO6,mass,(m i hi).1,(m i hi).2]
 rfl
theorem i0m
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))/\h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I)(hi:i∈ugf D t):
 ∃k,6450<=k/\∃j,b.a9I f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain⟨e,E,_⟩:=(b.alK i ht).2 h1
 refine⟨(b.aO6 (some (x i))).UD [y D i],by rw[aO6,KA.f3R _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[a9I,Sum.elim_inl,KA.ulr,KA.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem i0i(i:I)(hi:i∈Z₀):
 ∃j,b.a9I f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 10500:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem i0u(i:I)(hi:i∈Nq D t):
 ∃j,b.a9I f h u₀ u₁ M j=ah9 (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def cfd(M:Finset L)(i:K):ℕ:=∑v∈MA M,(b.aO6 v).OT i
theorem i0L(a:ME D U P S r t u g ix Di)
 (lowG:∀j∈Z₀,D.k j=0){i:K}(hi:i∈U) :
 b.acw M i<=b.cfd M i+8250*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈MA M,(if v∈V then 8250 else 0)<=8250*good D P S t i Z₀:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold acw cfd
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L)(h:KA.cv7 D v k)(sc:d.af0 i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>KA.cv7 D v k/\d.af0 i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[aer (Option.some.inj (hu.symm.trans hl))]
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
 rw[KA.points,KA.points,mul_comm 8250,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.af0 i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.af0 i k then KA.bH6 d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold KA.bH6
 by_cases sc:d.af0 i k<;>by_cases goal:KA.cv7 D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def b2J(T:Finset I)(i:K):Option L→ℕ
 | none=>(b.aO6 none).ugd i
 | some v=>(b.aO6 (some v)).ugd i+ukJ T 10500 v+ukJ (Nq D t) 20000 v
theorem i0y(T:Finset I)(i:K)(v:L)(hv:v∈M)(h:0<b.b2J T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.aO6 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[b2J,KA.ugd,KA.aGm,d,ukJ,no] at h
theorem iZq(M:Finset L)
 (h:cbE (b.ac8 M) D.n0 (Df D t) r.natDegree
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
 have e:=i0a h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ aer,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem iZJ(T:Finset I)(i:K):
 b.cfd M i+5*(10500*T.card+20000*Df D t)<=
  5*(b.b2J T i none+∑v∈M,b.b2J T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=MA M) fun v _=>(b.aO6 v).bsR i)
 rw[<-Finset.mul_sum,aIB M (fun v=>(b.aO6 v).ugd i)] at z
 change b.cfd M i<=_ at z
 simp only[b2J,Finset.sum_add_distrib,u47 _ w.FU]
 change _<=5*((b.aO6 none).ugd i+
   ((∑v∈M,(b.aO6 (some v)).ugd i)+10500*T.card+20000*Df D t))
 omega
end
section
variable (f h:Option L->List L->L[X])(u₀ u₁:I->K)
abbrev bmn(M:Finset L):=cv3 (b.ac8 M) D.n0 (Df D t) r.natDegree (regular D).card D.n3
variable {z:L}{A:L[X]}{T:Finset I}{i:K}{B:Box}{c:Col B->L}
theorem f3V
 (p:b.aNg f h u₀ u₁ M i z A T)
 (check:aq9 (b.a9I f h u₀ u₁ M) c)
 (v:Option L)(hv:v∈MA M):
 (X:L[X])^(b.b2J T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.aO6 v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine(b.aO6 v).bti v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[b2J,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=aer he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.aGu _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[KA.f4d _ D (some (x m)) (p.aGu _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.aO6 (some (x m))).ugd i=0:=by
    apply KA.f4d
    rw[dry]
    exact KA.blank.bmh (by rw[KA.self,ite_eq_right (show ¬KA.blank.akD i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem i1c(N:aJY L (b.bmn M))(m:N.m=2000)
 (p:b.aNg f h u₀ u₁ M i z A T)
 {c:Col (b.bmn M)->L}
 (check:aq9 (b.a9I f h u₀ u₁ M) c)(ok:aiJ c N.matrix)
 (G:L[X])(pd:A.natDegree<=1048575)(jS:G∣N.jS z)
 (cu:IsCoprime G N.u)(cv:IsCoprime G N.v)(gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.bmn M).W<b.cfd M i+5*(10500*T.card+20000*Df D t+2000*G.natDegree)):
 azY c z A=0:=by
 refine vanish N c ok z A G pd jS cu cv gap M (b.b2J T i)
  (fun x hx e=>ex x (b.i0y T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.f3V f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.f3V f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.iZJ w T i
 rw[m]
 omega
end
section
def dDU(M:Finset L):Prop:=
 cbE (b.ac8 M) D.n0 (Df D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem i0H(a:ME D U P S r t u g ix Di)(ct:adH D)
 (pay:crK D r t u ix)(lowG:∀j∈Z₀,D.k j=0)(eq:Z₀.card=D.n0){i:K}(hi:i∈U)(l k:ℕ)
 (lk:l<=D.n0)(kg:k<=r.natDegree)(deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476421<=good D P S t i Z₀+l+Df D t)
 (no:¬uij D r t u ix (2560+l+Df D t) k 515):
 b.dDU M/\5*(b.bmn M).W<b.cfd M i+5*(10500*l+20000*Df D t+2000*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.a9w w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine iZW (a:=(S i).natDegree) ps wf (aGG D) pay.aoM.1 pay.aoM.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.cNp a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[aLF,cover] at er
 unfold TK.H at er
 have sw:=b.i0L (M:=M) a lowG hi
 clear*-er ok sw
 omega
end
section
open Og (aax)
open ucb Fa Fe.Gl BCHKSSubstitutionVanish
open ubx (linePow)
def iEz(q:ℕ):aax:=
 ⟨true,938,10503817920,131,133,427713,9644291710,(if q=1 then 20146012478 else 35470968684),0,0⟩
theorem iZS{W:ℕ}{T z0 z1:Finset I}(v:I→ℕ)
 (ckf:Disjoint z0 z1)
 (h:W+1950*z0.card+6000*z1.card<=12450*1476421+305003550)
 (k0:∀i∈z0,10500<=v i)(k1:∀i∈z1,6450<=v i)(k2:∀i:I,i∉z0->i∉z1->12450<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6225:ℤ)*((T.card:ℤ)-1476421)<=305003550:=by
 have lb (i:I):12450<=v i+(if i∈z0 then 1950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp ckf h0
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
theorem iHh{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 {E:Finset K}{P:K->K[X]}{Az:K->Finset I}
 (ok:b.dDU M)(z0:Finset I)(z0c:z0.card=D.n0)(ckf:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]}(qn:Q≠0)(qd:Q.natDegree<=17653)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*364799000)
 (wt:tG Q wY<=(b.bmn M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10500<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6450<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0->i∉ugf D t->12450<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 PC u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:tG Q wY<=21500000000:=wt.trans (iZy ok)
 have nh3:=ok.defic
 have h1c:=uv0 D t
 have hd:tG Q wY+1950*z0.card+6000*(ugf D t).card<=12450*1476421+305003550:=by
  rw[z0c]
  change tG Q wY<=bnD _ _ _ _ _ _ at wt
  clear*-wt nh3 h1c
  omega
 have ticket:adN u₀ u₁ q E P Az (4579999999900000000*q):=
  adN.lineOrder Q 6225 17653 (q*364799000) 21500000000 305003550
   (iEz q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>iZS (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    ckf hd k0 k1 k2)
 refine⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
