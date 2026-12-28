import ProximityPrize.SubmissionBinaryLower.Line60
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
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
structure RangeE68 (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10933
 many:reg+n3≤2097152
 joint1:j≤n1
 manyE:2074000≤reg+n3
 defic:uua F n j r reg n3+4100*n+10050*(n1-j)≤14100*1476980+303144000
theorem uBYI {F n j r k reg n3 n1:ℕ} (h:RangeE68 F n j r k reg n3 n1):uua F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem uAhq (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=uua F n j r reg n3
 1000000000000*L+2196610000000*reg+4682640000000*n3 ≤
   10485659713*1000000000000+1000478*F+2500172030000000*n+
   10000096730000000*j+194667960000000*r ∧
 10485659713*1000000000000+1000478*F+2500172030000000*n+
   10000096730000000*j+194667960000000*r <
   1000000000000*(L+1)+2196610000000*reg+4682640000000*n3:=by
 dsimp only
 set S:=10485659713*1000000000000+1000478*F+2500172030000000*n+
   10000096730000000*j+194667960000000*r
 have hs:2196610000000*reg+4682640000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-2196610000000*reg-4682640000000*n3+2196610000000*reg+4682640000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-2196610000000*reg-4682640000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-2196610000000*reg-4682640000000*n3) (b:=1000000000000) (by decide)
 unfold uua
 constructor<;>linarith only[eq,hd1,hd2]
/-- The uua already controls the number of active sites. -/
theorem uAv3 {F n j r k reg n3 n1:ℕ} (h:RangeE68 F n j r k reg n3 n1):
 F≤10660000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhq F n j r reg n3 many).2
 omega
theorem uCC3 {F n j r k reg n3 n1 A:ℕ} (h:RangeE68 F n j r k reg n3 n1)
 (a:2500000*(6*A)+
    (3*(360026846+1)*213262500000+2500000*14099*14100*14101)*reg+
    (3*(360026846+1)*450000000000+2500000*19999*20000*20001)*n3 ≤
    3*(360026846+1)*100050*F+
    2500000*((3*(360026846+1)*10000*10001-9999*10000*10001)*n+
             (3*(360026846+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 2790 (uua F n j r reg n3+360026846*r+20000*k) 1048575)<
 Fintype.card (Col (u6h F n j r reg n3)):=by
 have c:=columns (u6h F n j r reg n3)
 simp only[u6h] at c ⊢
 have funds:=uAv3 h
 rcases h with ⟨h1,h2,h3,h4,h56,h7,manyE,h9⟩
 obtain ⟨_,hhi⟩:=uAhq F n j r reg n3 h56
 have hcap:1048575*2790≤uua F n j r reg n3+360026846*r+20000*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2790 (uua F n j r reg n3+360026846*r+20000*k) 1048575 hcap
 linarith only[c,mw,a,hhi,h4,funds,manyE,h1,h2,show r≤10933 by omega,Nat.zero_le reg,Nat.zero_le n3]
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
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
section
open ug2
section
theorem uBlm {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:uAZJ ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix≤1640000) (few:n≤15000) (large:2074000≤reg+v)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:q≤dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+40500*1476980+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db≤g+a):
 RangeE68 F n j db (db+dt+ix) reg v m ∧
 5*uua F n j db reg v<E+5*(10000*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=uAhq F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uua F n j db reg v:ℤ)+2196610000000*reg+4682640000000*v ≤
   10485659713*1000000000000+1000478*F+2500172030000000*n+
   10000096730000000*j+194667960000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,large,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(uua F n j db reg v:ℤ)+4100*n+10050*((m-j:ℕ):ℤ)≤14100*1476980+303144000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+40500*1476980+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+40500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)≤dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(uua F n j db reg v:ℤ)<E+5*(10000*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace uc7
variable (a:uc7)
theorem uDPx {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500):
 2500000*(6*a.uf3 360026846)+
  (3*(360026846+1)*213262500000+2500000*14099*14100*14101)≤
  3*(360026846+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.sizeT_one 360026846 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.mass60 k=14100:=by unfold mass60 scale;rw[hw]
 have htri:=uk8 14100 360026846 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDP5 {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000):
 2500000*(6*a.uf3 360026846)+
  (3*(360026846+1)*450000000000+2500000*19999*20000*20001)≤
  3*(360026846+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.sizeT_one 360026846 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.mass60 k=20000:=by unfold mass60 scale;rw[hw]
 have htri:=uk8 20000 360026846 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def usz (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.d z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10000)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVS (M:Finset L):
 ug2.billT 360026846 (b.usz f h u₀ u₁ M)=
   (∑v∈places M,(b.d v).uf3 360026846)+
   Z₀.card*Fintype.card (TriangleT 10000 360026846)+
   ucL D t*Fintype.card (TriangleT 20000 360026846):=by
 rw[ug2.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.usz f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.d x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.usz f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10000:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.usz f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.d x_1.val).mass60 x_2.val) 360026846))=
   ∑v∈places M,(b.d v).uf3 360026846:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.d v).uf3 360026846)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.d i.val).mass60 k) 360026846))
 rw[hL]
include w
theorem uDJ2 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.d v).uf3 360026846))+
  (3*(360026846+1)*213262500000+2500000*14099*14100*14101)*(regular D).card+
  (3*(360026846+1)*450000000000+2500000*19999*20000*20001)*D.n3 ≤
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
  have:=x_inj (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.d v).uf3 360026846))+Creg*(regular D).card+C3*D.n3≤_
 rw[funds,valR,valR3,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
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
   exact (b.d _).sizeT_le 360026846
theorem uC9C (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:RangeE68 (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=u6h (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.billT B.T (b.usz f h u₀ u₁ M)+
  Fintype.card (TriangleW 2790 (B.W+360026846*r.natDegree+20000*(r.natDegree+t.natDegree+ix)) 1048575)<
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
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.usz f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 14100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usz,Sum.elim_inl,uc7.ulr,uc7.mass60,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem uCOr
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.usz f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usz,Sum.elim_inl,uc7.ulr,uc7.mass60,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem uCOj
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,4050≤k∧∃j,b.usz f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.d (some (x i))).mass60 [y D i],by unfold uc7.mass60 scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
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
def u5e (T:Finset I) (i:K):Option L→ℕ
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
 simp[u5e,uc7.ugd,uc7.pack60,d,ukJ,no] at h
theorem uBS9 (M:Finset L)
 (h:RangeE68 (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card≤200000000:=by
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
 have e:=uAv3 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
include w in
theorem uBjC (T:Finset I) (i:K):
 b.reward M i+5*(10000*T.card+20000*ucL D t)≤
  5*(b.u5e T i none+∑v∈M,b.u5e T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.d v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.d v).ugd i)] at z
 change b.reward M i≤_ at z
 simp only[u5e,Finset.sum_add_distrib,u47 _ w.grid]
 change _≤5*((b.d none).ugd i+
   ((∑v∈M,(b.d (some v)).ugd i)+10000*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev boxE68 (M:Finset L):=u6h (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem uBAa
 (p:b.Proof60 f h u₀ u₁ M i z A T)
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
   have:=x_inj he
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
    exact uc7.blank.zero_value (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhJ (N:Motion L (b.boxE68 M)) (m:N.m=2790)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.boxE68 M)→ L}
 (check:Meets (b.usz f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxE68 M).W<b.reward M i+5*(10000*T.card+20000*ucL D t+2790*G.natDegree)):
 sectionValue c z A=0:=by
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
def uARF (M:Finset L):Prop:=
 RangeE68 (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGZ (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:AccountE68 D r t u ix) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1476980≤good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2081+l+ucL D t) k 510):
 b.uARF M∧5*(b.boxE68 M).W<b.reward M i+5*(10000*l+20000*ucL D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 have large:2074000≤(regular D).card+D.n3:=by
  have a0:D.n0+D.n1≤19000:=by exact_mod_cast pay.base.2.2.1
  have sz:=sumsR D
  omega
 refine uBlm (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2 large
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 clear * - er ok
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def capE68 (q:ℕ):CapWitness:=
 ⟨true,1159,9360545221,147,113,428292,11893832084,(if q=1 then 21252280153 else 36558733847),0,0⟩
theorem uBkW {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+4100*z0.card+10050*z1.card≤14100*1476980+303144000)
 (k0:∀i∈z0,10000≤v i) (k1:∀i∈z1,4050≤v i) (k2:∀i:I,i∉z0→i∉z1→14100≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(7050:ℤ)*((T.card:ℤ)-1476980)≤303144000:=by
 have lb (i:I):14100≤v i+(if i∈z0 then 4100 else 0)+(if i∈z1 then 10050 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 4100 else 0)≤4100*z0.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 4100 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 10050 else 0)≤10050*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 10050 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem payE68 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.uARF M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤20000)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*360026846)
 (wt:ubm Q wY≤(b.boxE68 M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10000≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,4050≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉ugf D t→14100≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4283000000000000000*q):=by
 have sz:ubm Q wY≤21500000000:=wt.trans (uBYI ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+4100*z0.card+10050*(ugf D t).card≤14100*1476980+303144000:=by
  rw[z0c]
  change ubm Q wY≤uua _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4282999999900000000*q):=
  SliceTicket.lineOrder Q 7050 20000 (q*360026846) 21500000000 303144000
   (capE68 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkW (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4282999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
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
local notation (priority := high) "X" => Polynomial.X
section
def uub (F n j r reg n3:ℕ):ℕ:=
 (9635279908*1000000000000+1088771*F+2720813530000000*n+
  10882610560000000*j+211847510000000*r-
  848706220000000*reg-1220575820000000*n3)/1000000000000
def uAAR (F n j r reg n3:ℕ):Box:=⟨1048575,uub F n j r reg n3,18378,364799000,by decide⟩
structure RangeG68 (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10933
 many:reg+n3≤2097152
 joint1:j≤n1
 defic:uub F n j r reg n3+2950*n+8900*(n1-j)≤12950*1476980+299000000
theorem uAqI {F n j r k reg n3 n1:ℕ} (h:RangeG68 F n j r k reg n3 n1):uub F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem uAhr (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=uub F n j r reg n3
 1000000000000*L+848706220000000*reg+1220575820000000*n3 ≤
   9635279908*1000000000000+1088771*F+2720813530000000*n+
   10882610560000000*j+211847510000000*r ∧
 9635279908*1000000000000+1088771*F+2720813530000000*n+
   10882610560000000*j+211847510000000*r <
   1000000000000*(L+1)+848706220000000*reg+1220575820000000*n3:=by
 dsimp only
 set S:=9635279908*1000000000000+1088771*F+2720813530000000*n+
   10882610560000000*j+211847510000000*r
 have hs:848706220000000*reg+1220575820000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-848706220000000*reg-1220575820000000*n3+848706220000000*reg+1220575820000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-848706220000000*reg-1220575820000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-848706220000000*reg-1220575820000000*n3) (b:=1000000000000) (by decide)
 unfold uub
 constructor<;>linarith only[eq,hd1,hd2]
/-- The uub already controls the number of active sites. -/
theorem uCHR {F n j r k reg n3 n1:ℕ} (h:RangeG68 F n j r k reg n3 n1):
 F≤14000000000000000:=by
 have up:=uAqI h
 have many:=h.many
 have lo:=(uAhr F n j r reg n3 many).2
 omega
theorem uCC4 {F n j r k reg n3 n1 A:ℕ} (h:RangeG68 F n j r k reg n3 n1)
 (a:2500000*(6*A)+
    (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)*reg+
    (3*(364799000+1)*112146625000000+2500000*18849*18850*18851)*n3 ≤
    3*(364799000+1)*100050*F+
    2500000*((3*(364799000+1)*10000*10001-9999*10000*10001)*n+
             (3*(364799000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 2790 (uub F n j r reg n3+364799000*r+18378*k) 1048575)<
 Fintype.card (Col (uAAR F n j r reg n3)):=by
 have c:=columns (uAAR F n j r reg n3)
 simp only[uAAR] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=uAhr F n j r reg n3 h56
 have hcap:1048575*2790≤uub F n j r reg n3+364799000*r+18378*k+1:=by linarith only[a,hhi,h56]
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
section
open ug2
section
theorem uBln {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:uAZK ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix≤1640000) (few:n≤15000)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:q≤dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+34750*1476980+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+34750*(l+j)) (degree:db≤g+a):
 RangeG68 F n j db (db+dt+ix) reg v m ∧
 5*uub F n j db reg v<E+5*(10000*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=uAhr F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uub F n j db reg v:ℤ)+848706220000000*reg+1220575820000000*v ≤
   9635279908*1000000000000+1088771*F+2720813530000000*n+
   10882610560000000*j+211847510000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(uub F n j db reg v:ℤ)+2950*n+8900*((m-j:ℕ):ℤ)≤12950*1476980+299000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+34750*1476980+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+34750*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)≤dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(uub F n j db reg v:ℤ)<E+5*(10000*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def uACM (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i) ∧ k=[y D i] ∧ (D.k i=2 ∨ D.k i=3)
def u0g (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if uACM D v k ∧ 20000≤a.d.wt k then a.d.wt k-5750 else a.d.wt k
def utw (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0g a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0g
    split <;> omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem uA8Y (D:ubN) (v:Option L) (k:List L):
 (a.utw D v).d.wt k ≤ a.d.wt k:=by
 change u0g a D v k≤a.d.wt k
 unfold u0g
 split <;> omega
theorem uCW1 (D:ubN) (v:Option L) (k:List L):
 (a.utw D v).mass60 k ≤ a.mass60 k:=by
 have h:=a.uA8Y D v k
 unfold mass60 scale
 omega
theorem uBPx (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.utw D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[←h]
 exact Finset.sum_le_sum (s:=a.pack60 i) fun k _=>a.uCW1 D v k
theorem uAVN {i:I} (hi:D.k i=2 ∨ D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:20000≤t):
 (a.utw D (some (x i))).mass60 [y D i]=scale (t-5750):=by
 have h:uACM D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi⟩
 change scale (u0g a D (some (x i)) [y D i])=_
 rw[u0g,hw,ite_eq_left ⟨h,ht⟩]
theorem uCW9 {i:I} (hi:D.k i=1) :
 (a.utw D (some (x i))).mass60 [y D i]=a.mass60 [y D i]:=by
 have h:¬uACM D (some (x i)) [y D i]:=by
  rintro ⟨j,hj,_,h⟩
  have:=x_inj (Option.some.inj hj)
  subst j
  omega
 change scale (u0g a D (some (x i)) [y D i])=_
 rw[u0g,ite_eq_right (fun q=>h q.1)]
 rfl
theorem oneG68 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (TriangleT ((a.utw D v).mass60 k) 364799000))≤3*(364799000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.utw D v).sizeT_one 364799000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8Y D v k) _))
theorem allG68 (D:ubN) (v:Option L) :
 2500000*(6*(a.utw D v).uf3 364799000)≤3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneG68 D v hj
theorem uDPy (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.utw D v).mass60 k=12950):
 2500000*(6*(a.utw D v).uf3 364799000)+
  (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)≤
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.utw D v).mass60 j) 364799000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneG68 D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=uk8 12950 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDP6 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.utw D v).mass60 k=18850):
 2500000*(6*(a.utw D v).uf3 364799000)+
  (3*(364799000+1)*112146625000000+2500000*18849*18850*18851)≤
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.utw D v).mass60 j) 364799000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneG68 D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=uk8 18850 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev dG68 (v:Option L):uc7:=(b.d v).utw D v
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def us0 (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.dG68 z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10000)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVT (M:Finset L):
 ug2.billT 364799000 (b.us0 f h u₀ u₁ M)=
   (∑v∈places M,(b.dG68 v).uf3 364799000)+
   Z₀.card*Fintype.card (TriangleT 10000 364799000)+
   ucL D t*Fintype.card (TriangleT 20000 364799000):=by
 rw[ug2.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.us0 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dG68 x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us0 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10000:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.us0 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.dG68 x_1.val).mass60 x_2.val) 364799000))=
   ∑v∈places M,(b.dG68 v).uf3 364799000:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.dG68 v).uf3 364799000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.dG68 i.val).mass60 k) 364799000))
 rw[hL]
include w
theorem uDJ3 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.dG68 v).uf3 364799000))+
  (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)*(regular D).card+
  (3*(364799000+1)*112146625000000+2500000*18849*18850*18851)*D.n3 ≤
  3*(364799000+1)*100050*b.funds M:=by
 let Creg:=3*(364799000+1)*77984887500000+2500000*12949*12950*12951
 let C3:=3*(364799000+1)*112146625000000+2500000*18849*18850*18851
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
  have:=x_inj (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.dG68 v).uf3 364799000))+Creg*(regular D).card+C3*D.n3≤_
 rw[funds,valR,valR3,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d _).uDPy D (some (x i)) mi mw ((b.d (some (x i))).uAVN (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by omega))).1 hk3
   exact (b.d _).uDP6 D (some (x i)) mi mw ((b.d (some (x i))).uAVN (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d _).allG68 D _
theorem uC9E (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:RangeG68 (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAR (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.billT B.T (b.us0 f h u₀ u₁ M)+
  Fintype.card (TriangleW 2790 (B.W+364799000*r.natDegree+18378*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC4 a
 dsimp only[uAAR]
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
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.us0 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12950:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVN (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us0,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,dG68,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOs
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us0 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 18850:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVN (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us0,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,dG68,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOk
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,4050≤k∧∃j,b.us0 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.dG68 (some (x i))).mass60 [y D i],by rw[dG68,uc7.uCW9 _ h1];unfold uc7.mass60 scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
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
def u8b (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.dG68 v).credit i
theorem uDHn (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U) :
 b.reward M i ≤ b.u8b M i + 5750*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 5750 else 0)≤5750*good D P S t i Z₀:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward u8b
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.uACM D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.mark j inR
   have p:=bd i hi
   change (b.d (some (x j))).scored i [y D j] at sc
   rw[uc7.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:kept50 D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact ((b.mark13 j (a.clear j (by omega))).1 three).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.uACM D v k ∧ d.scored i k
 have count:Uv.card≤1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[x_inj (Option.some.inj (hu.symm.trans hl))]
 have lim:5750*Uv.card≤(if v∈V then 5750 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 5750,←smul_eq_mul,←Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)≤
  (∑k∈d.d.keys,if d.scored i k then uc7.u0g d D v k else 0)+_
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0g
 by_cases sc:d.scored i k <;> by_cases goal:uc7.uACM D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split) <;> omega
def u5f (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.dG68 none).ugd i
 | some v=>(b.dG68 (some v)).ugd i+ukJ T 10000 v+ukJ (J60 D t) 20000 v
theorem uCTJ (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5f T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dG68 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5f,uc7.ugd,uc7.pack60,d,ukJ,no] at h
theorem uBTA (M:Finset L)
 (h:RangeG68 (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card≤200000000:=by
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
 have e:=uCHR h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
include w in
theorem uBjD (T:Finset I) (i:K):
 b.u8b M i+5*(10000*T.card+20000*ucL D t)≤
  5*(b.u5f T i none+∑v∈M,b.u5f T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.dG68 v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.dG68 v).ugd i)] at z
 change b.u8b M i≤_ at z
 simp only[u5f,Finset.sum_add_distrib,u47 _ w.grid]
 change _≤5*((b.dG68 none).ugd i+
   ((∑v∈M,(b.dG68 (some v)).ugd i)+10000*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev boxG68 (M:Finset L):=uAAR (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem uBAb
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 (check:Meets (b.us0 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5f T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dG68 v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.dG68 v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5f,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=x_inj he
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
   have e:(b.dG68 (some (x m))).ugd i=0:=by
    apply uc7.uBPx
    rw[dry]
    exact uc7.blank.zero_value (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhK (N:Motion L (b.boxG68 M)) (m:N.m=2790)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.boxG68 M)→ L}
 (check:Meets (b.us0 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxG68 M).W<b.u8b M i+5*(10000*T.card+20000*ucL D t+2790*G.natDegree)):
 sectionValue c z A=0:=by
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
def uARG (M:Finset L):Prop:=
 RangeG68 (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGa (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:AccountG68 D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1476980≤good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2081+l+ucL D t) k 510):
 b.uARG M∧5*(b.boxG68 M).W<b.u8b M i+5*(10000*l+20000*ucL D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBln (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 have sw:=b.uDHn (M:=M) a lowG hi
 clear * - er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def capG68 (q:ℕ):CapWitness:=
 ⟨true,1143,9489656190,145,114,428291,11731529137,(if q=1 then 21219088175 else 36573501365),0,0⟩
theorem uBkX {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+2950*z0.card+8900*z1.card≤12950*1476980+299000000)
 (k0:∀i∈z0,10000≤v i) (k1:∀i∈z1,4050≤v i) (k2:∀i:I,i∉z0→i∉z1→12950≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6475:ℤ)*((T.card:ℤ)-1476980)≤299000000:=by
 have lb (i:I):12950≤v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 8900 else 0):=by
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
 have c1:(∑i∈T,if i∈z1 then 8900 else 0)≤8900*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 8900 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem payG68 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.uARG M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤18378)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*364799000)
 (wt:ubm Q wY≤(b.boxG68 M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10000≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,4050≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉ugf D t→12950≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4283000000000000000*q):=by
 have sz:ubm Q wY≤21500000000:=wt.trans (uAqI ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+2950*z0.card+8900*(ugf D t).card≤12950*1476980+299000000:=by
  rw[z0c]
  change ubm Q wY≤uub _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4282999999900000000*q):=
  SliceTicket.lineOrder Q 6475 18378 (q*364799000) 21500000000 299000000
   (capG68 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkX (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4282999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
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
