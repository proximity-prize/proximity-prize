import ProximityPrize.SubmissionBinaryLower.Line60
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
def uua (F n j r reg n3:ℕ):ℕ:=
 (10485659713*1000000000000+1000478*F+2500172030000000*n+
  10000096730000000*j+194667960000000*r-
  2196610000000*reg-4682640000000*n3)/1000000000000
def u6h (F n j r reg n3:ℕ):Box:=⟨1048575,uua F n j r reg n3,20000,360026846,by decide⟩
structure FE2 (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 DP2:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 Bjw:j<=n1
 Lp0:2074000<=reg+n3
 BNZ:uua F n j r reg n3+4100*n+10050*(n1-j)<=14100*1476660+306528000
theorem Rlk {F n j r k reg n3 n1:ℕ} (h:FE2 F n j r k reg n3 n1):uua F n j r reg n3<=21500000000:=by
 have:=h.BNZ
 omega
private theorem K2 (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=uua F n j r reg n3
 1000000000000*L+2196610000000*reg+4682640000000*n3<=
   10485659713*1000000000000+1000478*F+2500172030000000*n+
   10000096730000000*j+194667960000000*r/\
 10485659713*1000000000000+1000478*F+2500172030000000*n+
   10000096730000000*j+194667960000000*r<
   1000000000000*(L+1)+2196610000000*reg+4682640000000*n3:=by
 dsimp only
 set S:=10485659713*1000000000000+1000478*F+2500172030000000*n+
   10000096730000000*j+194667960000000*r
 have hs:2196610000000*reg+4682640000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-2196610000000*reg-4682640000000*n3+2196610000000*reg+4682640000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-2196610000000*reg-4682640000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-2196610000000*reg-4682640000000*n3) (b:=1000000000000) (by decide)
 unfold uua
 constructor<;>linarith only[eq,hd1,hd2]
theorem MyF {F n j r k reg n3 n1:ℕ} (h:FE2 F n j r k reg n3 n1):
 F<=10660000000000000:=by
 have up:=h.BNZ
 have many:=h.many
 have lo:=(K2 F n j r reg n3 many).2
 omega
theorem SCj {F n j r k reg n3 n1 A:ℕ} (h:FE2 F n j r k reg n3 n1)
 (a:2500000*(6*A)+
    (3*(360026846+1)*213262500000+2500000*14099*14100*14101)*reg+
    (3*(360026846+1)*450000000000+2500000*19999*20000*20001)*n3<=
    3*(360026846+1)*100050*F+
    2500000*((3*(360026846+1)*10000*10001-9999*10000*10001)*n+
             (3*(360026846+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (BQh 2790 (uua F n j r reg n3+360026846*r+20000*k) 1048575)<
 Fintype.card (Col (u6h F n j r reg n3)):=by
 have c:=CxO (u6h F n j r reg n3)
 simp only[u6h] at c ⊢
 have AUJ:=MyF h
 rcases h with ⟨h1,h2,h3,h4,h56,h7,Lp0,h9⟩
 obtain ⟨_,hhi⟩:=K2 F n j r reg n3 h56
 have Abb:1048575*2790<=uua F n j r reg n3+360026846*r+20000*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2790 (uua F n j r reg n3+360026846*r+20000*k) 1048575 Abb
 linarith only[c,mw,a,hhi,h4,AUJ,Lp0,h1,h2,show r<=10933 by omega,Nat.zero_le reg,Nat.zero_le n3]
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
open ube ubQ ubQ.ub2 ubQ.ub2.Wz
attribute [local irreducible] LY
open ubQ.ub2.ugW (A19 ALf BPA)
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix XC:ℕ}
section
open ug2
section
theorem Rtr {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:Jid ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+220*dt+90*n+183*ix<=1640000) (few:n<=15000) (ZU:2074000<=reg+v)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:q<=dt)
 (A9H:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (BXI:10000*(w-1048574+4*(a+dt+ix))+40500*1476660+9500*v<=
    E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db<=g+a):
 FE2 F n j db (db+dt+ix) reg v m/\
 5*uua F n j db reg v<E+5*(10000*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=OB shape
 obtain ⟨hlo,_⟩:=K2 F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have BSh:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=OB wf
  have h1:=Int.ofNat_le.mpr A9H
  push_cast at h1
  linarith only[h1,h0]
 have BiW:(1000000000000:ℤ)*(uua F n j db reg v:ℤ)+2196610000000*reg+4682640000000*v<=
   10485659713*1000000000000+1000478*F+2500172030000000*n+
   10000096730000000*j+194667960000000*db:=by exact_mod_cast hlo
 have BiY:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,OB sm,OB sm,h56,jm,ZU,?_⟩,?_⟩
 .have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=OB jm
  have hq0:(0:ℤ)<=q:=by positivity
  have Tj:(0:ℤ)<=h:=by positivity
  have:(uua F n j db reg v:ℤ)+4100*n+10050*((m-j:ℕ):ℤ)<=14100*1476660+306528000:=by
   linarith only[p2,BSh,hbk,BiW,BiY,hmZ,hq0,Tj]
  exact_mod_cast this
 .have CMg:10000*((w:ℤ)-1048574+4*(a+dt+ix))+40500*1476660+9500*v<=
     E+10000*(4*db+du+4*dt+q+h)+40500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=OB wf
   have h1:=Int.ofNat_le.mpr BXI
   push_cast at h1
   linarith only[h1,h0]
  have B6j:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have COi:(q:ℤ)<=dt:=by exact_mod_cast gg
  have CMf:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uua F n j db reg v:ℤ)<E+5*(10000*l+20000*j+2790*g):=by
   linarith only[p1,BSh,hbk,BiW,BiY,CMg,B6j,COi,CMf]
  exact_mod_cast this
end
noncomputable section
namespace uc7
variable (a:uc7)
theorem Sma {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500):
 2500000*(6*a.uf3 360026846)+
  (3*(360026846+1)*213262500000+2500000*14099*14100*14101)<=
  3*(360026846+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.DEB 360026846 (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have hm:a.AK1 k=14100:=by unfold AK1 scale;rw[hw]
 have A5C:=uk8 14100 360026846 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem SmM {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000):
 2500000*(6*a.uf3 360026846)+
  (3*(360026846+1)*450000000000+2500000*19999*20000*20001)<=
  3*(360026846+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.DEB 360026846 (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have hm:a.AK1 k=20000:=by unfold AK1 scale;rw[hw]
 have A5C:=uk8 20000 360026846 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
end uc7
namespace udI.AOj
variable {M:Finset L} {ABn:Finset I} (b:AOj U D P S r t u g ix ABn)
variable (w:CMA M U D P S r t u g)
section
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
def usz (M:Finset L):b.Dnm M->Center L:=
 Sum.elim (fun z=>(b.d z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 10000)
   (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 20000))
theorem RjW (M:Finset L):
 ug2.BF4 360026846 (b.usz f h Kc Kl M)=
   (∑v∈AB9 M,(b.d v).uf3 360026846)+
   ABn.card*Fintype.card (AN2 10000 360026846)+
   YX D t*Fintype.card (AN2 20000 360026846):=by
 rw[ug2.BF4,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:AB9 M) (y:(b.d x.val).d.keys),(b.usz f h Kc Kl M (Sum.inl ⟨x,y⟩)).m=(b.d x.val).AK1 y.val:=fun _ _=>rfl
 have h2:∀(a:ABn),(b.usz f h Kc Kl M (Sum.inr (Sum.inl a))).m=10000:=fun _=>rfl
 have h3:∀(a:vA D t),(b.usz f h Kc Kl M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(vA D t).card=YX D t:=rfl
 rw[hJ]
 have hL:(∑x_1:AB9 M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (AN2 ((b.d x_1.val).AK1 x_2.val) 360026846))=
   ∑v∈AB9 M,(b.d v).uf3 360026846:=by
  rw[<-Finset.sum_coe_sort (AB9 M) (fun v=>(b.d v).uf3 360026846)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (AN2 ((b.d i.val).AK1 k) 360026846))
 rw[hL]
include w
theorem Sj9 (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3):
 2500000*(6*(∑v∈AB9 M,(b.d v).uf3 360026846))+
  (3*(360026846+1)*213262500000+2500000*14099*14100*14101)*(regular D).card+
  (3*(360026846+1)*450000000000+2500000*19999*20000*20001)*D.n3<=
  3*(360026846+1)*100050*b.AUJ M:=by
 let BMP:=3*(360026846+1)*213262500000+2500000*14099*14100*14101
 let C3:=3*(360026846+1)*450000000000+2500000*19999*20000*20001
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have CPO:R⊆AB9 M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have CMq:R3⊆AB9 M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have AYr:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=AaR (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>AaR (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko Mt.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=US i;omega
 have COe:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>AaR (Option.some.inj g))).trans h3c
 have CPS:BMP*(regular D).card=∑v∈AB9 M,if v∈R then BMP else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr CPO,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have CMw:C3*D.n3=∑v∈AB9 M,if v∈R3 then C3 else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr CMq,Finset.sum_const,COe,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈AB9 M,(b.d v).uf3 360026846))+BMP*(regular D).card+C3*D.n3<=_
 rw[AUJ,CPS,CMw,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases hR:v∈R
 .have h3:v∉R3:=Finset.disjoint_left.mp AYr hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.Ya i hi
  exact (b.d _).Sma mi mw
 .by_cases h3:v∈R3
  .simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.A00 i (cl i (by omega))).1 hk3
   exact (b.d _).SmM mi mw
  .simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d _).LKx 360026846
theorem SAU (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3) (zn:ABn.card=D.n0)
 (a:FE2 (b.AUJ M) D.n0 (YX D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=u6h (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
 ug2.BF4 B.T (b.usz f h Kc Kl M)+
  Fintype.card (BQh 2790 (B.W+360026846*r.natDegree+20000*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply SCj a
 dsimp only[u6h]
 rw[b.RjW,zn]
 have sv:=b.Sj9 w cl US
 have htn:=uk8 10000 360026846 (by decide)
 have htj:=uk8 20000 360026846 (by decide)
 have hn:6*(D.n0*Fintype.card (AN2 10000 360026846))+D.n0*((10000-1)*10000*(10000+1))=D.n0*(3*10000*(10000+1)*(360026846+1)):=by
  calc 6*(D.n0*Fintype.card (AN2 10000 360026846))+D.n0*((10000-1)*10000*(10000+1))
      =D.n0*(6*Fintype.card (AN2 10000 360026846)+(10000-1)*10000*(10000+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(YX D t*Fintype.card (AN2 20000 360026846))+YX D t*((20000-1)*20000*(20000+1))=YX D t*(3*20000*(20000+1)*(360026846+1)):=by
  calc 6*(YX D t*Fintype.card (AN2 20000 360026846))+YX D t*((20000-1)*20000*(20000+1))
      =YX D t*(6*Fintype.card (AN2 20000 360026846)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 linarith only[sv,hn,hj]
theorem SMW
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈regular D):∃j,b.usz f h Kc Kl M j=
 Apu (x i) (ι (Kc i)) (ι (Kl i)) 14100:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.Ya i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usz,Sum.elim_inl,uc7.ulr,uc7.AK1,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem SMO
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.usz f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 20000:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.A00 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usz,Sum.elim_inl,uc7.ulr,uc7.AK1,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem SMG
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,4050<=k/\∃j,b.usz f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) k:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.A00 i ht).2 h1
 refine ⟨(b.d (some (x i))).AK1 [y D i],by unfold uc7.AK1 scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usz,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem SL8 (i:I) (hi:i∈ABn):
 ∃j,b.usz f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 10000:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem SLj (i:I) (hi:i∈vA D t):
 ∃j,b.usz f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u5e (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.d none).ugd i
 | some v=>(b.d (some v)).ugd i+ukJ T 10000 v+ukJ (vA D t) 20000 v
theorem SOg (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5e T i (some v)):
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
 simp[u5e,uc7.ugd,uc7.Bus,d,ukJ,no] at h
theorem Rg5 (M:Finset L)
 (h:FE2 (b.AUJ M) D.n0 (YX D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card<=200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=b.AUJ M:=by
  unfold AUJ
  rw[B06]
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
 have e:=MyF h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ AaR,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem Rr4 (T:Finset I) (i:K):
 b.APv M i+5*(10000*T.card+20000*YX D t)<=
  5*(b.u5e T i none+∑v∈M,b.u5e T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=AB9 M) fun v _=>(b.d v).DnD i)
 rw[<-Finset.mul_sum,B06 M (fun v=>(b.d v).ugd i)] at z
 change b.APv M i<=_ at z
 simp only[u5e,Finset.sum_add_distrib,u47 _ w.oD]
 change _<=5*((b.d none).ugd i+
   ((∑v∈M,(b.d (some v)).ugd i)+10000*T.card+20000*YX D t))
 omega
end
section
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
abbrev DPv (M:Finset L):=u6h (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B->L}
theorem M1y
 (p:b.CCu f h Kc Kl M i z A T)
 (check:BG6 (b.usz f h Kc Kl M) c)
 (v:Option L) (hv:v∈AB9 M):
 (X:L[X])^(b.u5e T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.d v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.d v).Dah v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5e,ukJ,ukJ]
  split_ifs with ht hj hj
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=AaR he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.AhT _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[(p.AhT _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.d (some (x m))).ugd i=0:=by
    rw[dry]
    exact uc7.blank.DZY (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.AMp i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  .simpa using step
include w in
theorem S1f (N:B49 L (b.DPv M)) (m:N.m=2790)
 (p:b.CCu f h Kc Kl M i z A T)
 {c:Col (b.DPv M)->L}
 (check:BG6 (b.usz f h Kc Kl M) c) (ok:Acf c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (MG:G∣N.MG z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (O1:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.DPv M).W<b.APv M i+5*(10000*T.card+20000*YX D t+2790*G.natDegree)):
 BfJ c z A=0:=by
 refine Adi N c ok z A G pd MG cu cv O1 M (b.u5e T i)
  (fun x hx e=>ex x (b.SOg T i x hx e)) ?_ ?_ ?_
 .intro x hx
  exact b.M1y f h Kc Kl p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 .exact b.M1y f h Kc Kl p check none (Finset.mem_insert_self _ _)
 have:=b.Rr4 w T i
 rw[m]
 omega
end
section
def H92 (M:Finset L):Prop:=
 FE2 (b.AUJ M) D.n0 (YX D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem Siv (a:udI D U P S r t u g ix XC) (ct:AYY D)
 (KX:Fkw D r t u ix) (eq:ABn.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476660<=good D P S t i ABn+l+YX D t)
 (no:¬uij D r t u ix (2401+l+YX D t) k 515):
 b.H92 M/\5*(b.DPv M).W<b.APv M i+5*(10000*l+20000*YX D t+2790*k):=by
 have ps:=KX.work a.tn _ _ lk kg no
 have A9H:=b.DE6 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at A9H
 have wf:5242874<=D.Mg:=by
  have h:=D.ARc
  norm_num[wY] at h
  omega
 have ZU:2074000<=(regular D).card+D.n3:=by
  have a0:D.n0+D.n1<=20272:=by exact_mod_cast KX.base.2.2.1
  have sz:=ByU D
  omega
 refine Rtr (a:=(S i).natDegree) ps wf (ByU D) KX.AoU.1 KX.AoU.2 ZU
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact A9H) ?_ deg
 rw[B47,cover] at er
 unfold N47.H at er
 clear * - er ok
 omega
end
section
open udo (AQc)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (Tg)
def OyU (q:ℕ):AQc:=
 ⟨true,1108,9173334317,150,118,427967,12035510104,(if q=1 then 21206747269 else 36396829070),0,0⟩
theorem Rs3 {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (AYr:Disjoint z0 z1)
 (h:W+4100*z0.card+10050*z1.card<=14100*1476660+306528000)
 (k0:∀i∈z0,10000<=v i) (k1:∀i∈z1,4050<=v i) (k2:∀i:I,i∉z0→i∉z1->14100<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(7050:ℤ)*((T.card:ℤ)-1476660)<=306528000:=by
 have lb (i:I):14100<=v i+(if i∈z0 then 4100 else 0)+(if i∈z1 then 10050 else 0):=by
  by_cases h0:i∈z0
  .have h1:i∉z1:=Finset.disjoint_left.mp AYr h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  .by_cases h1:i∈z1
   .simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   .simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have ACa:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at ACa
 have c0:(∑i∈T,if i∈z0 then 4100 else 0)<=4100*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 4100 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 10050 else 0)<=10050*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 10050 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem O2t {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (ok:b.H92 M) (z0:Finset I) (z0c:z0.card=D.n0) (AYr:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=20000)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*360026846)
 (wt:Vi Q wY<=(b.DPv M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10000<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k1:∀i∈ugf D t,4050<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k2:∀i:I,i∉z0→i∉ugf D t->14100<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 have sz:Vi Q wY<=21500000000:=wt.trans (Rlk ok)
 have Ag7:=ok.BNZ
 have h1c:=uv0 D t
 have hd:Vi Q wY+4100*z0.card+10050*(ugf D t).card<=14100*1476660+306528000:=by
  rw[z0c]
  change Vi Q wY<=uua _ _ _ _ _ _ at wt
  clear * - wt Ag7 h1c
  omega
 have AOE:AaN Kc Kl q E P Az (4579999999900000000*q):=
  AaN.lineOrder Q 7050 20000 (q*360026846) 21500000000 306528000
   (OyU q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>Rs3 (fun i=>YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
    AYr hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>AOE,?_⟩
 .intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
