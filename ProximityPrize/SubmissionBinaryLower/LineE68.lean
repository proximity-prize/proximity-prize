import ProximityPrize.SubmissionBinaryLower.Line60

local instance pricingForLineE68 : ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Pricing72 := ⟨false⟩

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.Affine60
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
def levelE68 (F n j r reg n3:ℕ):ℕ:=
 (10485659664*1000000000000+1000478*F+2500172030000000*n+
  10000096730000000*j+194667960000000*r-
  2196610000000*reg-4682640000000*n3)/1000000000000
def crateE68 (F n j r reg n3:ℕ):Box:=⟨1048575,levelE68 F n j r reg n3,20000,360248819,by decide⟩
structure RangeE68 (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10887
 many:reg+n3≤2097152
 joint1:j≤n1
 manyE:2074000≤reg+n3
 defic:levelE68 F n j r reg n3+4100*n+10050*(n1-j)≤14100*1477140+304800000
theorem ceilingE68 {F n j r k reg n3 n1:ℕ} (h:RangeE68 F n j r k reg n3 n1):levelE68 F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem level_boundsE68 (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=levelE68 F n j r reg n3
 1000000000000*L+2196610000000*reg+4682640000000*n3 ≤
   10485659664*1000000000000+1000478*F+2500172030000000*n+
   10000096730000000*j+194667960000000*r ∧
 10485659664*1000000000000+1000478*F+2500172030000000*n+
   10000096730000000*j+194667960000000*r <
   1000000000000*(L+1)+2196610000000*reg+4682640000000*n3:=by
 dsimp only
 set S:=10485659664*1000000000000+1000478*F+2500172030000000*n+
   10000096730000000*j+194667960000000*r
 have hs:2196610000000*reg+4682640000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-2196610000000*reg-4682640000000*n3+2196610000000*reg+4682640000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-2196610000000*reg-4682640000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-2196610000000*reg-4682640000000*n3) (b:=1000000000000) (by decide)
 unfold levelE68
 constructor<;>linarith only[eq,hd1,hd2]
/-- The levelE68 already controls the number of active sites. -/
theorem funds_ceiling68E68 {F n j r k reg n3 n1:ℕ} (h:RangeE68 F n j r k reg n3 n1):
 F≤10660000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(level_boundsE68 F n j r reg n3 many).2
 omega
theorem fieldEnoughE68 {F n j r k reg n3 n1 A:ℕ} (h:RangeE68 F n j r k reg n3 n1)
 (a:2500000*(6*A)+
    (3*(360248819+1)*213262500000+2500000*14099*14100*14101)*reg+
    (3*(360248819+1)*450000000000+2500000*19999*20000*20001)*n3 ≤
    3*(360248819+1)*100050*F+
    2500000*((3*(360248819+1)*10000*10001-9999*10000*10001)*n+
             (3*(360248819+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 2790 (levelE68 F n j r reg n3+360248819*r+20000*k) 1048575)<
 Fintype.card (Col (crateE68 F n j r reg n3)):=by
 have c:=columns (crateE68 F n j r reg n3)
 simp only[crateE68] at c ⊢
 have funds:=funds_ceiling68E68 h
 rcases h with ⟨h1,h2,h3,h4,h56,h7,manyE,h9⟩
 obtain ⟨_,hhi⟩:=level_boundsE68 F n j r reg n3 h56
 have hcap:1048575*2790≤levelE68 F n j r reg n3+360248819*r+20000*k+1:=by linarith only[a,hhi,h56]
 have mw:=rows_sizeW_eq 2790 (levelE68 F n j r reg n3+360248819*r+20000*k) 1048575 hcap
 linarith only[c,mw,a,hhi,h4,funds,manyE,h1,h2,show r≤10887 by omega,Nat.zero_le reg,Nat.zero_le n3]
end
end
end ProximityPrize.SubmissionBinaryLower.Affine60
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 5000000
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
open Affine60
section
theorem directBoundE68 {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:TermsE68 ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:15*(db+dt+ix)+10*(n+dt)+ix≤160000 ∨ 15*(db+dt+ix)+2*dt≤163308) (few:n≤15000) (large:2074000≤reg+v)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:q≤dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+40500*1477140+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db≤g+a):
 RangeE68 F n j db (db+dt+ix) reg v m ∧
 5*levelE68 F n j db reg v<E+5*(10000*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=level_boundsE68 F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(levelE68 F n j db reg v:ℤ)+2196610000000*reg+4682640000000*v ≤
   10485659664*1000000000000+1000478*F+2500172030000000*n+
   10000096730000000*j+194667960000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,large,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(levelE68 F n j db reg v:ℤ)+4100*n+10050*((m-j:ℕ):ℤ)≤14100*1477140+304800000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+40500*1477140+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+40500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)≤dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(levelE68 F n j db reg v:ℤ)<E+5*(10000*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace Slot47
variable (a:Slot47)
theorem sizeT_save_regE68 {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500):
 2500000*(6*a.sizeT60 360248819)+
  (3*(360248819+1)*213262500000+2500000*14099*14100*14101)≤
  3*(360248819+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.sizeT_one 360248819 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.mass60 k=14100:=by unfold mass60 scale;rw[hw]
 have htri:=rows_sizeT_eq 14100 360248819 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem sizeT_save_threeE68 {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000):
 2500000*(6*a.sizeT60 360248819)+
  (3*(360248819+1)*450000000000+2500000*19999*20000*20001)≤
  3*(360248819+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.sizeT_one 360248819 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.mass60 k=20000:=by unfold mass60 scale;rw[hw]
 have htri:=rows_sizeT_eq 20000 360248819 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
end Slot47
namespace Graph47.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def marksE68 (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.d z.1.val).center60 z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10000)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem billTE68 (M:Finset L):
 Affine60.billT 360248819 (b.marksE68 f h u₀ u₁ M)=
   (∑v∈places M,(b.d v).sizeT60 360248819)+
   Z₀.card*Fintype.card (TriangleT 10000 360248819)+
   Tloss47 D t*Fintype.card (TriangleT 20000 360248819):=by
 rw[Affine60.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.marksE68 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.d x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.marksE68 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10000:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.marksE68 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=Tloss47 D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.d x_1.val).mass60 x_2.val) 360248819))=
   ∑v∈places M,(b.d v).sizeT60 360248819:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.d v).sizeT60 360248819)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.d i.val).mass60 k) 360248819))
 rw[hL]
include w
theorem saveE68 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.d v).sizeT60 360248819))+
  (3*(360248819+1)*213262500000+2500000*14099*14100*14101)*(regular D).card+
  (3*(360248819+1)*450000000000+2500000*19999*20000*20001)*D.n3 ≤
  3*(360248819+1)*100050*b.funds M:=by
 let Creg:=3*(360248819+1)*213262500000+2500000*14099*14100*14101
 let C3:=3*(360248819+1)*450000000000+2500000*19999*20000*20001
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
 change 2500000*(6*(∑v∈places M,(b.d v).sizeT60 360248819))+Creg*(regular D).card+C3*D.n3≤_
 rw[funds,valR,valR3,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d _).sizeT_save_regE68 mi mw
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by omega))).1 hk3
   exact (b.d _).sizeT_save_threeE68 mi mw
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d _).sizeT_le 360248819
theorem priceE68 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:RangeE68 (b.funds M) D.n0 (Tloss47 D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=crateE68 (b.funds M) D.n0 (Tloss47 D t) r.natDegree (regular D).card D.n3
 Affine60.billT B.T (b.marksE68 f h u₀ u₁ M)+
  Fintype.card (TriangleW 2790 (B.W+360248819*r.natDegree+20000*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply fieldEnoughE68 a
 dsimp only[crateE68]
 rw[b.billTE68,zn]
 have sv:=b.saveE68 w cl kcap
 have htn:=rows_sizeT_eq 10000 360248819 (by decide)
 have htj:=rows_sizeT_eq 20000 360248819 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 10000 360248819))+D.n0*((10000-1)*10000*(10000+1))=D.n0*(3*10000*(10000+1)*(360248819+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 10000 360248819))+D.n0*((10000-1)*10000*(10000+1))
      = D.n0*(6*Fintype.card (TriangleT 10000 360248819)+(10000-1)*10000*(10000+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(Tloss47 D t*Fintype.card (TriangleT 20000 360248819))+Tloss47 D t*((20000-1)*20000*(20000+1))=Tloss47 D t*(3*20000*(20000+1)*(360248819+1)):=by
  calc 6*(Tloss47 D t*Fintype.card (TriangleT 20000 360248819))+Tloss47 D t*((20000-1)*20000*(20000+1))
      = Tloss47 D t*(6*Fintype.card (TriangleT 20000 360248819)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 linarith only[sv,hn,hj]
theorem insuredE68
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.marksE68 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 14100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marksE68,Sum.elim_inl,Slot47.center60,Slot47.mass60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem insured3_E68
 (m:∀i∈threeSet60 D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈threeSet60 D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.marksE68 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marksE68,Sum.elim_inl,Slot47.center60,Slot47.mass60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem insured1_E68
 (m:∀i∈oneLive60 D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈oneLive60 D t):
 ∃k,4050≤k∧∃j,b.marksE68 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.d (some (x i))).mass60 [y D i],by unfold Slot47.mass60 scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marksE68,Sum.elim_inl,Slot47.center60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem insured0_E68 (i:I) (hi:i∈Z₀):
 ∃j,b.marksE68 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 10000:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem insuredJ_E68 (i:I) (hi:i∈J60 D t):
 ∃j,b.marksE68 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def tallyE68 (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.d none).value60 i
 | some v=>(b.d (some v)).value60 i+bonus60 T 10000 v+bonus60 (J60 D t) 20000 v
theorem liveE68 (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.tallyE68 T i (some v)):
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
 simp[tallyE68,Slot47.value60,Slot47.pack60,d,bonus60,no] at h
theorem active_sizeE68 (M:Finset L)
 (h:RangeE68 (b.funds M) D.n0 (Tloss47 D t) r.natDegree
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
 have e:=funds_ceiling68E68 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
include w in
theorem creditE68 (T:Finset I) (i:K):
 b.reward M i+5*(10000*T.card+20000*Tloss47 D t)≤
  5*(b.tallyE68 T i none+∑v∈M,b.tallyE68 T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.d v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.d v).value60 i)] at z
 change b.reward M i≤_ at z
 simp only[tallyE68,Finset.sum_add_distrib,overlay60 _ w.grid]
 change _≤5*((b.d none).value60 i+
   ((∑v∈M,(b.d (some v)).value60 i)+10000*T.card+20000*Tloss47 D t))
 omega
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev boxE68 (M:Finset L):=crateE68 (b.funds M) D.n0 (Tloss47 D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem overlay_dvdE68
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 (check:Meets (b.marksE68 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.tallyE68 T i v)∣(fiber c v z).eval (localP60 A v):=by
 have step:(X:L[X])^((b.d v).value60 i)∣(fiber c v z).eval (localP60 A v):=by
  refine (b.d v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[tallyE68,bonus60,bonus60]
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
theorem sweepE68 (N:Motion L (b.boxE68 M)) (m:N.m=2790)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.boxE68 M)→ L}
 (check:Meets (b.marksE68 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.active60 M,IsCoprime (X-C x) G)
 (many:5*(b.boxE68 M).W<b.reward M i+5*(10000*T.card+20000*Tloss47 D t+2790*G.natDegree)):
 sectionValue c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.tallyE68 T i)
  (fun x hx e=>ex x (b.liveE68 T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.overlay_dvdE68 f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.overlay_dvdE68 f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.creditE68 w T i
 rw[m]
 omega
end
section
def RoomE68 (M:Finset L):Prop:=
 RangeE68 (b.funds M) D.n0 (Tloss47 D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem rebateE68 (a:Graph47 D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:AccountE68 D r t u ix) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1477140≤good D P S t i Z₀+l+Tloss47 D t)
 (no:¬shade49 D r t u ix (1921+l+Tloss47 D t) k 510):
 b.RoomE68 M∧5*(b.boxE68 M).W<b.reward M i+5*(10000*l+20000*Tloss47 D t+2790*k):=by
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
 refine directBoundE68 (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2 large
  (Tloss47_t D a.tn) (Tloss47_n D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold earnedBack71;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 clear * - er ok
 omega
end
section
open B6407IntFarkas (CapWitness)
open B6407NativeLabelAssembly P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (linePow)
def capE68 (q:ℕ):CapWitness:=
 if q=1 then ⟨true,1100,11466667896,120,115,428450,11954298586,23418869330,0,0⟩ else ⟨true,1100,11466667896,120,115,428450,11954298586,40861678951,0,0⟩
theorem deficitE68 {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+4100*z0.card+10050*z1.card≤14100*1477140+304800000)
 (k0:∀i∈z0,10000≤v i) (k1:∀i∈z1,4050≤v i) (k2:∀i:I,i∉z0→i∉z1→14100≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(7050:ℤ)*((T.card:ℤ)-1477140)≤304800000:=by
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
 (ok:b.RoomE68 M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (oneLive60 D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤20000)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*360248819)
 (wt:weightedSupportDegree Q wY≤(b.boxE68 M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10000≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈oneLive60 D t,4050≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉oneLive60 D t→14100≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4320000000000000000*q):=by
 have sz:weightedSupportDegree Q wY≤21500000000:=wt.trans (ceilingE68 ok)
 have debt:=ok.defic
 have h1c:=oneLive_card60 D t
 have hd:weightedSupportDegree Q wY+4100*z0.card+10050*(oneLive60 D t).card≤14100*1477140+304800000:=by
  rw[z0c]
  change weightedSupportDegree Q wY≤levelE68 _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4319999999900000000*q):=
  SliceTicket.lineOrder Q 7050 20000 (q*360248819) 21500000000 304800000
   (capE68 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>deficitE68 (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4319999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
