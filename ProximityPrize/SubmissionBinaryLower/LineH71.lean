import ProximityPrize.SubmissionBinaryLower.Line60

local instance pricingForLineH71 : ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Pricing72 := ⟨false⟩

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.Affine60
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
def levelH71 (F n j r reg n3:ℕ):ℕ:=
 (5930383372*1000000000000+1249017*F+3345076270000000*n+
  13661437860000000*j+243027250000000*r-
  1056572180000000*reg-2096702950000000*n3)/1000000000000
def crateH71 (F n j r reg n3:ℕ):Box:=⟨1048575,levelH71 F n j r reg n3,16020,340000000,by decide⟩
structure RangeH71 (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10887
 many:reg+n3≤2097152
 joint1:j≤n1
 defic:levelH71 F n j r reg n3+2950*n+6000*(n1-j)≤11284*1477140+322000000
theorem ceilingH71 {F n j r k reg n3 n1:ℕ} (h:RangeH71 F n j r k reg n3 n1):levelH71 F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem level_boundsH71 (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=levelH71 F n j r reg n3
 1000000000000*L+1056572180000000*reg+2096702950000000*n3 ≤
   5930383372*1000000000000+1249017*F+3345076270000000*n+
   13661437860000000*j+243027250000000*r ∧
 5930383372*1000000000000+1249017*F+3345076270000000*n+
   13661437860000000*j+243027250000000*r <
   1000000000000*(L+1)+1056572180000000*reg+2096702950000000*n3:=by
 dsimp only
 set S:=5930383372*1000000000000+1249017*F+3345076270000000*n+
   13661437860000000*j+243027250000000*r
 have hs:1056572180000000*reg+2096702950000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-1056572180000000*reg-2096702950000000*n3+1056572180000000*reg+2096702950000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-1056572180000000*reg-2096702950000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-1056572180000000*reg-2096702950000000*n3) (b:=1000000000000) (by decide)
 unfold levelH71
 constructor<;>linarith only[eq,hd1,hd2]
/-- The levelH71 already controls the number of active sites. -/
theorem funds_ceiling68H71 {F n j r k reg n3 n1:ℕ} (h:RangeH71 F n j r k reg n3 n1):
 F≤14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(level_boundsH71 F n j r reg n3 many).2
 omega
theorem fieldEnoughH71 {F n j r k reg n3 n1 A:ℕ} (h:RangeH71 F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    96178374864729037500000*(n1-j)+
    (3*(340000000+1)*178923662500000+2500000*11283*11284*11285)*reg+
    (3*(340000000+1)*262232400000000+2500000*17183*17184*17185)*n3 ≤
    3*(340000000+1)*100050*F+
    2500000*((3*(340000000+1)*8334*8335-8333*8334*8335)*n+
             (3*(340000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 2790 (levelH71 F n j r reg n3+340000000*r+16020*k) 1048575)<
 Fintype.card (Col (crateH71 F n j r reg n3)):=by
 have c:=columns (crateH71 F n j r reg n3)
 simp only[crateH71] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=level_boundsH71 F n j r reg n3 h56
 have hcap:1048575*2790≤levelH71 F n j r reg n3+340000000*r+16020*k+1:=by linarith only[a,hhi,h56]
 have mw:=rows_sizeW_eq 2790 (levelH71 F n j r reg n3+340000000*r+16020*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.Affine60
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
variable {i:ℕ}
section
open Affine60
section
theorem directBoundH71 {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:TermsH71 ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:15*(db+dt+ix)+10*(n+dt)+ix≤160000 ∨ 15*(db+dt+ix)+2*dt≤163308) (few:n≤15000)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:q≤dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+26420*1477140+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+26420*(l+j)) (degree:db≤g+a):
 RangeH71 F n j db (db+dt+ix) reg v m ∧
 5*levelH71 F n j db reg v<E+5*(8334*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=level_boundsH71 F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(levelH71 F n j db reg v:ℤ)+1056572180000000*reg+2096702950000000*v ≤
   5930383372*1000000000000+1249017*F+3345076270000000*n+
   13661437860000000*j+243027250000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(levelH71 F n j db reg v:ℤ)+2950*n+6000*((m-j:ℕ):ℤ)≤11284*1477140+322000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+26420*1477140+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+26420*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)≤dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(levelH71 F n j db reg v:ℤ)<E+5*(8334*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace Slot47
def targetH71 (D:KerD45Data) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i) ∧ k=[y D i] ∧ (D.k i=2 ∨ D.k i=3 ∨ D.k i=1)
def lowerH71 (a:Slot47) (D:KerD45Data) (v:Option L) (k:List L):ℕ:=
 if targetH71 D v k ∧ 24080≤a.d.wt k then a.d.wt k-14080 else a.d.wt k
def shiftedH71 (a:Slot47) (D:KerD45Data) (v:Option L):Slot47:=
 ⟨⟨a.d.keys,lowerH71 a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold lowerH71
    split <;> omega⟩,a.live,a.word⟩
variable (a:Slot47)
theorem lower_leH71 (D:KerD45Data) (v:Option L) (k:List L):
 (a.shiftedH71 D v).d.wt k ≤ a.d.wt k:=by
 change lowerH71 a D v k≤a.d.wt k
 unfold lowerH71
 split <;> omega
theorem mass_leH71 (D:KerD45Data) (v:Option L) (k:List L):
 (a.shiftedH71 D v).mass60 k ≤ a.mass60 k:=by
 have h:=a.lower_leH71 D v k
 unfold mass60 scale
 omega
theorem value_zeroH71 (D:KerD45Data) (v:Option L) {i:K} (h:a.value60 i=0):
 (a.shiftedH71 D v).value60 i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[←h]
 exact Finset.sum_le_sum (s:=a.pack60 i) fun k _=>a.mass_leH71 D v k
theorem mass_gridH71 {i:I} (hi:D.k i=2 ∨ D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:24080≤t):
 (a.shiftedH71 D (some (x i))).mass60 [y D i]=scale (t-14080):=by
 have h:targetH71 D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (lowerH71 a D (some (x i)) [y D i])=_
 rw[lowerH71,hw,ite_eq_left ⟨h,ht⟩]
theorem mass_oneH71 {i:I} (hi:D.k i=1) (hw:40500≤a.d.wt [y D i]) :
 (a.shiftedH71 D (some (x i))).mass60 [y D i]=scale (a.d.wt [y D i]-14080):=by
 have h:targetH71 D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (lowerH71 a D (some (x i)) [y D i])=_
 rw[lowerH71,ite_eq_left ⟨h,by omega⟩]
theorem oneH71 (D:KerD45Data) (v:Option L) {k:List L} (hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (TriangleT ((a.shiftedH71 D v).mass60 k) 340000000))≤3*(340000000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.shiftedH71 D v).sizeT_one 340000000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.lower_leH71 D v k) _))
theorem allH71 (D:KerD45Data) (v:Option L) :
 2500000*(6*(a.shiftedH71 D v).sizeT60 340000000)≤3*(340000000+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH71 D v hj
theorem sizeT_save_regH71 (D:KerD45Data) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.shiftedH71 D v).mass60 k=11284):
 2500000*(6*(a.shiftedH71 D v).sizeT60 340000000)+
  (3*(340000000+1)*178923662500000+2500000*11283*11284*11285)≤
  3*(340000000+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.shiftedH71 D v).mass60 j) 340000000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH71 D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=rows_sizeT_eq 11284 340000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem sizeT_save_threeH71 (D:KerD45Data) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.shiftedH71 D v).mass60 k=17184):
 2500000*(6*(a.shiftedH71 D v).sizeT60 340000000)+
  (3*(340000000+1)*262232400000000+2500000*17183*17184*17185)≤
  3*(340000000+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.shiftedH71 D v).mass60 j) 340000000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH71 D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=rows_sizeT_eq 17184 340000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
/-- A live site of order one supplies a uniform saving even if its original
weight exceeds 40500.  At the endpoint the exact row count pays the cubic
term.  Beyond it, the extra quadratic saving already pays that term. -/
theorem sizeT_save_oneH71 (D:KerD45Data) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500≤a.d.wt [y D i]):
 2500000*(6*(a.shiftedH71 D (some (x i))).sizeT60 340000000)+96178374864729037500000≤
  3*(340000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.shiftedH71 D v).mass60 k) 340000000))+96178374864729037500000≤
      3*(340000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.shiftedH71 D (some (x i))).mass60 [y D i]) 340000000))+_≤_
  rw[a.mass_oneH71 hi hw]
  change 40500≤a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-14080)=b-2816:=by change scale (a.d.wt k-14080)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=rows_sizeT_eq 5284 340000000 (by decide)
   rw[show (8100:ℕ)-2816=5284 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101≤b by omega)
   rw[hq,show 8101+q-2816=5285+q by omega]
   have h1:=rows_sizeT_le (5285+q) 340000000
   linarith only[h1, Nat.zero_le q,Nat.zero_le (q^2)]
 unfold sizeT60 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.shiftedH71 D v).mass60 j) 340000000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH71 D v (Finset.mem_of_mem_erase hj))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end Slot47
namespace Graph47.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev dH71 (v:Option L):Slot47:=(b.d v).shiftedH71 D v
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def marksH71 (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.dH71 z.1.val).center60 z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 8334)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem billTH71 (M:Finset L):
 Affine60.billT 340000000 (b.marksH71 f h u₀ u₁ M)=
   (∑v∈places M,(b.dH71 v).sizeT60 340000000)+
   Z₀.card*Fintype.card (TriangleT 8334 340000000)+
   Tloss47 D t*Fintype.card (TriangleT 20000 340000000):=by
 rw[Affine60.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.marksH71 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH71 x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.marksH71 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=8334:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.marksH71 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=Tloss47 D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.dH71 x_1.val).mass60 x_2.val) 340000000))=
   ∑v∈places M,(b.dH71 v).sizeT60 340000000:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.dH71 v).sizeT60 340000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.dH71 i.val).mass60 k) 340000000))
 rw[hL]
include w
theorem saveH71 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.dH71 v).sizeT60 340000000))+
  (3*(340000000+1)*178923662500000+2500000*11283*11284*11285)*(regular D).card+
  (3*(340000000+1)*262232400000000+2500000*17183*17184*17185)*D.n3+
  96178374864729037500000*(oneLive60 D t).card ≤
  3*(340000000+1)*100050*b.funds M:=by
 let Creg:=3*(340000000+1)*178923662500000+2500000*11283*11284*11285
 let C3:=3*(340000000+1)*262232400000000+2500000*17183*17184*17185
 let C1:ℕ:=96178374864729037500000
 let R1:=(oneLive60 D t).image (fun i=>some (x i))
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
 have subR1:R1⊆places M:=by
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
 have valR1:C1*(oneLive60 D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(oneLive60 D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.dH71 v).sizeT60 340000000))+Creg*(regular D).card+C3*D.n3+C1*(oneLive60 D t).card≤_
 rw[funds,valR,valR3,valR1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases live:v∈R1
 ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp live
  obtain ⟨hi1,ht⟩:=(Finset.mem_filter.mp hi).2
  have nv:some (x i)∉R:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=x_inj (Option.some.inj he)
   subst j
   have hne:= (Finset.mem_filter.mp hj).2
   clear * - hi1 hne
   omega
  have n3:some (x i)∉R3:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=x_inj (Option.some.inj he)
   subst j
   have hne:= (Finset.mem_filter.mp hj).2
   clear * - hi1 hne
   omega
  have yes:some (x i)∈R1:=Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp only[nv,n3,yes,ite_true,ite_false,Nat.add_zero]
  obtain ⟨hk,hw,_⟩:=(b.mark13 i ht).2 hi1
  exact (b.d _).sizeT_save_oneH71 D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).sizeT_save_regH71 D (some (x i)) mi mw ((b.d (some (x i))).mass_gridH71 (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear * - hk3; omega))).1 hk3
   exact (b.d (some (x i))).sizeT_save_threeH71 D (some (x i)) mi mw ((b.d (some (x i))).mass_gridH71 (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).allH71 D v
theorem priceH71 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:RangeH71 (b.funds M) D.n0 (Tloss47 D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=crateH71 (b.funds M) D.n0 (Tloss47 D t) r.natDegree (regular D).card D.n3
 Affine60.billT B.T (b.marksH71 f h u₀ u₁ M)+
  Fintype.card (TriangleW 2790 (B.W+340000000*r.natDegree+16020*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply fieldEnoughH71 a (sumsR D)
 dsimp only[crateH71]
 rw[b.billTH71,zn]
 have sv:=b.saveH71 w cl kcap
 have htn:=rows_sizeT_eq 8334 340000000 (by decide)
 have htj:=rows_sizeT_eq 20000 340000000 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 8334 340000000))+D.n0*((8334-1)*8334*(8334+1))=D.n0*(3*8334*(8334+1)*(340000000+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 8334 340000000))+D.n0*((8334-1)*8334*(8334+1))
      = D.n0*(6*Fintype.card (TriangleT 8334 340000000)+(8334-1)*8334*(8334+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(Tloss47 D t*Fintype.card (TriangleT 20000 340000000))+Tloss47 D t*((20000-1)*20000*(20000+1))=Tloss47 D t*(3*20000*(20000+1)*(340000000+1)):=by
  calc 6*(Tloss47 D t*Fintype.card (TriangleT 20000 340000000))+Tloss47 D t*((20000-1)*20000*(20000+1))
      = Tloss47 D t*(6*Fintype.card (TriangleT 20000 340000000)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(oneLive60 D t).card=D.n1-Tloss47 D t:=by have hc:=oneLive_card60 D t;clear * - hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem insuredH71
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.marksH71 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 11284:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).mass_gridH71 (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[marksH71,Sum.elim_inl,Slot47.center60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,dH71,mass,(m i hi).1,(m i hi).2]
 rfl
theorem insured3_H71
 (m:∀i∈threeSet60 D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈threeSet60 D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.marksH71 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 17184:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).mass_gridH71 (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[marksH71,Sum.elim_inl,Slot47.center60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,dH71,mass,(m i hi).1,(m i hi).2]
 rfl
theorem insured1_H71
 (m:∀i∈oneLive60 D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈oneLive60 D t):
 ∃k,5284≤k∧∃j,b.marksH71 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.dH71 (some (x i))).mass60 [y D i],by rw[dH71,Slot47.mass_oneH71 _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marksH71,Sum.elim_inl,Slot47.center60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem insured0_H71 (i:I) (hi:i∈Z₀):
 ∃j,b.marksH71 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 8334:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem insuredJ_H71 (i:I) (hi:i∈J60 D t):
 ∃j,b.marksH71 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def rewardH71 (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.dH71 v).credit i
theorem reward_leH71 (a:Graph47 D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U) :
 b.reward M i ≤ b.rewardH71 M i + 14080*good D P S t i Z₀:=by
 let A:=(fitsProjective47 D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 14080 else 0)≤14080*good D P S t i Z₀:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward rewardH71
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:Slot47.targetH71 D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
  ·have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.mark j inR
   have p:=bd i hi
   change (b.d (some (x j))).scored i [y D j] at sc
   rw[Slot47.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:kept50 D P S t i Z₀ j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  ·exact ((b.mark13 j (a.clear j (by omega))).1 three).2.2 i hi sc
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>Slot47.targetH71 D v k ∧ d.scored i k
 have count:Uv.card≤1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[x_inj (Option.some.inj (hu.symm.trans hl))]
 have lim:14080*Uv.card≤(if v∈V then 14080 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[Slot47.points,Slot47.points,mul_comm 14080,←smul_eq_mul,←Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)≤
  (∑k∈d.d.keys,if d.scored i k then Slot47.lowerH71 d D v k else 0)+_
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold Slot47.lowerH71
 by_cases sc:d.scored i k <;> by_cases goal:Slot47.targetH71 D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split) <;> omega
def tallyH71 (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.dH71 none).value60 i
 | some v=>(b.dH71 (some v)).value60 i+bonus60 T 8334 v+bonus60 (J60 D t) 20000 v
theorem liveH71 (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.tallyH71 T i (some v)):
 v∈b.active60 M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH71 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[tallyH71,Slot47.value60,Slot47.pack60,d,bonus60,no] at h
theorem active_sizeH71 (M:Finset L)
 (h:RangeH71 (b.funds M) D.n0 (Tloss47 D t) r.natDegree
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
 have e:=funds_ceiling68H71 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
include w in
theorem creditH71 (T:Finset I) (i:K):
 b.rewardH71 M i+5*(8334*T.card+20000*Tloss47 D t)≤
  5*(b.tallyH71 T i none+∑v∈M,b.tallyH71 T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.dH71 v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.dH71 v).value60 i)] at z
 change b.rewardH71 M i≤_ at z
 simp only[tallyH71,Finset.sum_add_distrib,overlay60 _ w.grid]
 change _≤5*((b.dH71 none).value60 i+
   ((∑v∈M,(b.dH71 (some v)).value60 i)+8334*T.card+20000*Tloss47 D t))
 omega
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev boxH71 (M:Finset L):=crateH71 (b.funds M) D.n0 (Tloss47 D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem overlay_dvdH71
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 (check:Meets (b.marksH71 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.tallyH71 T i v)∣(fiber c v z).eval (localP60 A v):=by
 have step:(X:L[X])^((b.dH71 v).value60 i)∣(fiber c v z).eval (localP60 A v):=by
  refine (b.dH71 v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[tallyH71,bonus60,bonus60]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=x_inj he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[Slot47.value_zeroH71 _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact mark_dvd60 (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH71 (some (x m))).value60 i=0:=by
    apply Slot47.value_zeroH71
    rw[dry]
    exact Slot47.blank.zero_value (by rw[Slot47.self,ite_eq_right (show ¬Slot47.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact mark_dvd60 (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem sweepH71 (N:Motion L (b.boxH71 M)) (m:N.m=2790)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.boxH71 M)→ L}
 (check:Meets (b.marksH71 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.active60 M,IsCoprime (X-C x) G)
 (many:5*(b.boxH71 M).W<b.rewardH71 M i+5*(8334*T.card+20000*Tloss47 D t+2790*G.natDegree)):
 sectionValue c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.tallyH71 T i)
  (fun x hx e=>ex x (b.liveH71 T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.overlay_dvdH71 f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.overlay_dvdH71 f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.creditH71 w T i
 rw[m]
 omega
end
section
def RoomH71 (M:Finset L):Prop:=
 RangeH71 (b.funds M) D.n0 (Tloss47 D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem rebateH71 (a:Graph47 D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:AccountH71 D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1477140≤good D P S t i Z₀+l+Tloss47 D t)
 (no:¬shade49 D r t u ix (1921+l+Tloss47 D t) k 510):
 b.RoomH71 M∧5*(b.boxH71 M).W<b.rewardH71 M i+5*(8334*l+20000*Tloss47 D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine directBoundH71 (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2
  (Tloss47_t D a.tn) (Tloss47_n D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold earnedBack71;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 have sw:=b.reward_leH71 (M:=M) a lowG hi
 clear * - er ok sw
 omega
end
section
open B6407IntFarkas (CapWitness)
open B6407NativeLabelAssembly P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (linePow)
def capH71 (q:ℕ):CapWitness:=
 if q=1 then ⟨true,1100,11466667896,120,115,428450,12627815018,24092385762,0,0⟩ else ⟨true,1100,11466667896,120,115,428450,12627815018,41871953598,0,0⟩
theorem deficitH71 {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+2950*z0.card+6000*z1.card≤11284*1477140+322000000)
 (k0:∀i∈z0,8334≤v i) (k1:∀i∈z1,5284≤v i) (k2:∀i:I,i∉z0→i∉z1→11284≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5642:ℤ)*((T.card:ℤ)-1477140)≤322000000:=by
 have lb (i:I):11284≤v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 6000 else 0):=by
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
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)≤6000*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem payH71 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.RoomH71 M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (oneLive60 D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤16020)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*340000000)
 (wt:weightedSupportDegree Q wY≤(b.boxH71 M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,8334≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈oneLive60 D t,5284≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉oneLive60 D t→11284≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4320000000000000000*q):=by
 have sz:weightedSupportDegree Q wY≤21500000000:=wt.trans (ceilingH71 ok)
 have debt:=ok.defic
 have h1c:=oneLive_card60 D t
 have hd:weightedSupportDegree Q wY+2950*z0.card+6000*(oneLive60 D t).card≤11284*1477140+322000000:=by
  rw[z0c]
  change weightedSupportDegree Q wY≤levelH71 _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4319999999900000000*q):=
  SliceTicket.lineOrder Q 5642 16020 (q*340000000) 21500000000 322000000
   (capH71 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>deficitH71 (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4319999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
