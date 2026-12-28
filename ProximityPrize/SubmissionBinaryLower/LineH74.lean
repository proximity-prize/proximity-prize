import ProximityPrize.SubmissionBinaryLower.Line60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
def uug (F n j r reg n3:ℕ):ℕ:=
 (6465014764*1000000000000+1214152*F+4132329750000000*n+
  13173051870000000*j+43724030000000*r-
  909121730000000*reg-1804221350000000*n3)/1000000000000
def uAAW (F n j r reg n3:ℕ):Box:=⟨1048575,uug F n j r reg n3,16480,380000000,by decide⟩
structure RangeH74 (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10933
 many:reg+n3≤2097152
 joint1:j≤n1
 defic:uug F n j r reg n3+1508*n+6000*(n1-j)≤11608*1476820+285928640
theorem uBYN {F n j r k reg n3 n1:ℕ} (h:RangeH74 F n j r k reg n3 n1):uug F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem uAhw (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=uug F n j r reg n3
 1000000000000*L+909121730000000*reg+1804221350000000*n3 ≤
   6465014764*1000000000000+1214152*F+4132329750000000*n+
   13173051870000000*j+43724030000000*r ∧
 6465014764*1000000000000+1214152*F+4132329750000000*n+
   13173051870000000*j+43724030000000*r <
   1000000000000*(L+1)+909121730000000*reg+1804221350000000*n3:=by
 dsimp only
 set S:=6465014764*1000000000000+1214152*F+4132329750000000*n+
   13173051870000000*j+43724030000000*r
 have hs:909121730000000*reg+1804221350000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-909121730000000*reg-1804221350000000*n3+909121730000000*reg+1804221350000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-909121730000000*reg-1804221350000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-909121730000000*reg-1804221350000000*n3) (b:=1000000000000) (by decide)
 unfold uug
 constructor<;>linarith only[eq,hd1,hd2]
/-- The uug already controls the number of active sites. -/
theorem uCHW {F n j r k reg n3 n1:ℕ} (h:RangeH74 F n j r k reg n3 n1):
 F≤14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw F n j r reg n3 many).2
 omega
theorem uCC9 {F n j r k reg n3 n1 A:ℕ} (h:RangeH74 F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    97434910230681757500000*(n1-j)+
    (3*(380000000+1)*160380332500000+2500000*11607*11608*11609)*reg+
    (3*(380000000+1)*234131070000000+2500000*17507*17508*17509)*n3 ≤
    3*(380000000+1)*100050*F+
    2500000*((3*(380000000+1)*10100*10101-10099*10100*10101)*n+
             (3*(380000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 1200 (uug F n j r reg n3+380000000*r+16480*k) 1048575)<
 Fintype.card (Col (uAAW F n j r reg n3)):=by
 have c:=columns (uAAW F n j r reg n3)
 simp only[uAAW] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=uAhw F n j r reg n3 h56
 have hcap:1048575*1200≤uug F n j r reg n3+380000000*r+16480*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 1200 (uug F n j r reg n3+380000000*r+16480*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
variable {i:ℕ}
section
open ug2
section
theorem uBls {w n m v db dt du ix back j l g reg a h q F E boost:ℕ}
 (ps:uAZP ((w:ℤ)-5242874) n m v db dt du ix back j l g boost)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix≤1640000) (few:n≤15000)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:50*q+boost≤50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+28040*1476820+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+28040*(l+j)) (degree:db≤g+a):
 RangeH74 F n j db (db+dt+ix) reg v m ∧
 5*uug F n j db reg v<E+5*(10100*l+20000*j+1200*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=uAhw F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug F n j db reg v:ℤ)+909121730000000*reg+1804221350000000*v ≤
   6465014764*1000000000000+1214152*F+4132329750000000*n+
   13173051870000000*j+43724030000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(uug F n j db reg v:ℤ)+1508*n+6000*((m-j:ℕ):ℤ)≤11608*1476820+285928640:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+28040*1476820+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+28040*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+boost≤50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(uug F n j db reg v:ℤ)<E+5*(10100*l+20000*j+1200*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg boost]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def uACR (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i) ∧ k=[y D i] ∧ (D.k i=2 ∨ D.k i=3 ∨ D.k i=1)
def u0l (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if uACR D v k ∧ 22460≤a.d.wt k then a.d.wt k-12460 else a.d.wt k
def urC (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0l a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0l
    split <;> omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem uA8d (D:ubN) (v:Option L) (k:List L):
 (a.urC D v).d.wt k ≤ a.d.wt k:=by
 change u0l a D v k≤a.d.wt k
 unfold u0l
 split <;> omega
theorem uCW6 (D:ubN) (v:Option L) (k:List L):
 (a.urC D v).mass60 k ≤ a.mass60 k:=by
 have h:=a.uA8d D v k
 unfold mass60 scale
 omega
theorem uBP2 (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.urC D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[←h]
 exact Finset.sum_le_sum (s:=a.pack60 i) fun k _=>a.uCW6 D v k
theorem uAVS {i:I} (hi:D.k i=2 ∨ D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:22460≤t):
 (a.urC D (some (x i))).mass60 [y D i]=scale (t-12460):=by
 have h:uACR D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0l a D (some (x i)) [y D i])=_
 rw[u0l,hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t {i:I} (hi:D.k i=1) (hw:40500≤a.d.wt [y D i]) :
 (a.urC D (some (x i))).mass60 [y D i]=scale (a.d.wt [y D i]-12460):=by
 have h:uACR D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l a D (some (x i)) [y D i])=_
 rw[u0l,ite_eq_left ⟨h,by omega⟩]
theorem oneH74 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (TriangleT ((a.urC D v).mass60 k) 380000000))≤3*(380000000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.urC D v).sizeT_one 380000000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d D v k) _))
theorem allH74 (D:ubN) (v:Option L) :
 2500000*(6*(a.urC D v).uf3 380000000)≤3*(380000000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH74 D v hj
theorem uDP3 (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.urC D v).mass60 k=11608):
 2500000*(6*(a.urC D v).uf3 380000000)+
  (3*(380000000+1)*160380332500000+2500000*11607*11608*11609)≤
  3*(380000000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC D v).mass60 j) 380000000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH74 D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=uk8 11608 380000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.urC D v).mass60 k=17508):
 2500000*(6*(a.urC D v).uf3 380000000)+
  (3*(380000000+1)*234131070000000+2500000*17507*17508*17509)≤
  3*(380000000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC D v).mass60 j) 380000000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH74 D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=uk8 17508 380000000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
/-- A live site of order one supplies a uniform saving even if its original
weight exceeds 40500.  At the endpoint the exact row count pays the cubic
term.  Beyond it, the extra quadratic saving already pays that term. -/
theorem uDPv (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500≤a.d.wt [y D i]):
 2500000*(6*(a.urC D (some (x i))).uf3 380000000)+97434910230681757500000≤
  3*(380000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.urC D v).mass60 k) 380000000))+97434910230681757500000≤
      3*(380000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.urC D (some (x i))).mass60 [y D i]) 380000000))+_≤_
  rw[a.uA8t hi hw]
  change 40500≤a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-12460)=b-2492:=by change scale (a.d.wt k-12460)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 5608 380000000 (by decide)
   rw[show (8100:ℕ)-2492=5608 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101≤b by omega)
   rw[hq,show 8101+q-2492=5609+q by omega]
   have h1:=uABs (5609+q) 380000000
   linarith only[h1, Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC D v).mass60 j) 380000000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH74 D v (Finset.mem_of_mem_erase hj))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev dH74 (v:Option L):uc7:=(b.d v).urC D v
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def us5 (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.dH74 z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10100)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY (M:Finset L):
 ug2.billT 380000000 (b.us5 f h u₀ u₁ M)=
   (∑v∈places M,(b.dH74 v).uf3 380000000)+
   Z₀.card*Fintype.card (TriangleT 10100 380000000)+
   ucL D t*Fintype.card (TriangleT 20000 380000000):=by
 rw[ug2.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.us5 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH74 x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us5 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10100:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.us5 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.dH74 x_1.val).mass60 x_2.val) 380000000))=
   ∑v∈places M,(b.dH74 v).uf3 380000000:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.dH74 v).uf3 380000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.dH74 i.val).mass60 k) 380000000))
 rw[hL]
include w
theorem uDJ8 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.dH74 v).uf3 380000000))+
  (3*(380000000+1)*160380332500000+2500000*11607*11608*11609)*(regular D).card+
  (3*(380000000+1)*234131070000000+2500000*17507*17508*17509)*D.n3+
  97434910230681757500000*(ugf D t).card ≤
  3*(380000000+1)*100050*b.funds M:=by
 let Creg:=3*(380000000+1)*160380332500000+2500000*11607*11608*11609
 let C3:=3*(380000000+1)*234131070000000+2500000*17507*17508*17509
 let C1:ℕ:=97434910230681757500000
 let R1:=(ugf D t).image (fun i=>some (x i))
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
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.dH74 v).uf3 380000000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card≤_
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
  exact (b.d _).uDPv D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).uDP3 D (some (x i)) mi mw ((b.d (some (x i))).uAVS (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear * - hk3; omega))).1 hk3
   exact (b.d (some (x i))).uDQB D (some (x i)) mi mw ((b.d (some (x i))).uAVS (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).allH74 D v
theorem uC9J (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:RangeH74 (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.billT B.T (b.us5 f h u₀ u₁ M)+
  Fintype.card (TriangleW 1200 (B.W+380000000*r.natDegree+16480*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC9 a (sumsR D)
 dsimp only[uAAW]
 rw[b.uBVY,zn]
 have sv:=b.uDJ8 w cl kcap
 have htn:=uk8 10100 380000000 (by decide)
 have htj:=uk8 20000 380000000 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 10100 380000000))+D.n0*((10100-1)*10100*(10100+1))=D.n0*(3*10100*(10100+1)*(380000000+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 10100 380000000))+D.n0*((10100-1)*10100*(10100+1))
      = D.n0*(6*Fintype.card (TriangleT 10100 380000000)+(10100-1)*10100*(10100+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 380000000))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(380000000+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 380000000))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 380000000)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear * - hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO5
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.us5 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 11608:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us5,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,dH74,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us5 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 17508:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us5,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,dH74,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,5608≤k∧∃j,b.us5 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.dH74 (some (x i))).mass60 [y D i],by rw[dH74,uc7.uA8t _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us5,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh (i:I) (hi:i∈Z₀):
 ∃j,b.us5 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 10100:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD (i:I) (hi:i∈J60 D t):
 ∃j,b.us5 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.dH74 v).credit i
theorem uDHs (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U) :
 b.reward M i ≤ b.u8g M i + 12460*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 12460 else 0)≤12460*good D P S t i Z₀:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward u8g
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.uACR D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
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
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.uACR D v k ∧ d.scored i k
 have count:Uv.card≤1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[x_inj (Option.some.inj (hu.symm.trans hl))]
 have lim:12460*Uv.card≤(if v∈V then 12460 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 12460,←smul_eq_mul,←Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)≤
  (∑k∈d.d.keys,if d.scored i k then uc7.u0l d D v k else 0)+_
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0l
 by_cases sc:d.scored i k <;> by_cases goal:uc7.uACR D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split) <;> omega
def u5k (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.dH74 none).ugd i
 | some v=>(b.dH74 (some v)).ugd i+ukJ T 10100 v+ukJ (J60 D t) 20000 v
theorem uCTO (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5k T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH74 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k,uc7.ugd,uc7.pack60,d,ukJ,no] at h
theorem uBTF (M:Finset L)
 (h:RangeH74 (b.funds M) D.n0 (ucL D t) r.natDegree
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
 have e:=uCHW h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
include w in
theorem uBjI (T:Finset I) (i:K):
 b.u8g M i+5*(10100*T.card+20000*ucL D t)≤
  5*(b.u5k T i none+∑v∈M,b.u5k T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.dH74 v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.dH74 v).ugd i)] at z
 change b.u8g M i≤_ at z
 simp only[u5k,Finset.sum_add_distrib,u47 _ w.grid]
 change _≤5*((b.dH74 none).ugd i+
   ((∑v∈M,(b.dH74 (some v)).ugd i)+10100*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev boxH74 (M:Finset L):=uAAW (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem uBAg
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 (check:Meets (b.us5 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5k T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH74 v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.dH74 v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=x_inj he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.uBP2 _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH74 (some (x m))).ugd i=0:=by
    apply uc7.uBP2
    rw[dry]
    exact uc7.blank.zero_value (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP (N:Motion L (b.boxH74 M)) (m:N.m=1200)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.boxH74 M)→ L}
 (check:Meets (b.us5 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH74 M).W<b.u8g M i+5*(10100*T.card+20000*ucL D t+1200*G.natDegree)):
 sectionValue c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5k T i)
  (fun x hx e=>ex x (b.uCTO T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI w T i
 rw[m]
 omega
end
section
def uARL (M:Finset L):Prop:=
 RangeH74 (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:AccountH74 D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1476820≤good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.uARL M∧5*(b.boxH74 M).W<b.u8g M i+5*(10100*l+20000*ucL D t+1200*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.uAp3 a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 have sw:=b.uDHs (M:=M) a lowG hi
 clear * - er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def capH74 (q:ℕ):CapWitness:=
 ⟨true,1093,10268657817,134,117,428128,11223756157,(if q=1 then 21490316822 else 37369845149),0,0⟩
theorem uBkc {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+1508*z0.card+6000*z1.card≤11608*1476820+285928640)
 (k0:∀i∈z0,10100≤v i) (k1:∀i∈z1,5608≤v i) (k2:∀i:I,i∉z0→i∉z1→11608≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5804:ℤ)*((T.card:ℤ)-1476820)≤285928640:=by
 have lb (i:I):11608≤v i+(if i∈z0 then 1508 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 1508 else 0)≤1508*z0.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 1508 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)≤6000*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem payH74 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.uARL M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤16480)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*380000000)
 (wt:ubm Q wY≤(b.boxH74 M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10100≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,5608≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉ugf D t→11608≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:ubm Q wY≤21500000000:=wt.trans (uBYN ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+1508*z0.card+6000*(ugf D t).card≤11608*1476820+285928640:=by
  rw[z0c]
  change ubm Q wY≤uug _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4579999999900000000*q):=
  SliceTicket.lineOrder Q 5804 16480 (q*380000000) 21500000000 285928640
   (capH74 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkc (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega

end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
def uug76S (F n j r reg n3:ℕ):ℕ:=
 (7272214036*1000000000000+1164689*F+3825793620000000*n+
  12468717120000000*j+116468850000000*r-
  700271560000000*reg-1389966140000000*n3)/1000000000000
def uAAW76S (F n j r reg n3:ℕ):Box:=⟨1048575,uug76S F n j r reg n3,17180,339828630,by decide⟩
structure RangeH7476S (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10933
 many:reg+n3≤2097152
 joint1:j≤n1
 defic:uug76S F n j r reg n3+1950*n+6000*(n1-j)≤12100*1476820+322168000
theorem uBYN76S {F n j r k reg n3 n1:ℕ} (h:RangeH7476S F n j r k reg n3 n1):uug76S F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem uAhw76S (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=uug76S F n j r reg n3
 1000000000000*L+700271560000000*reg+1389966140000000*n3 ≤
   7272214036*1000000000000+1164689*F+3825793620000000*n+
   12468717120000000*j+116468850000000*r ∧
 7272214036*1000000000000+1164689*F+3825793620000000*n+
   12468717120000000*j+116468850000000*r <
   1000000000000*(L+1)+700271560000000*reg+1389966140000000*n3:=by
 dsimp only
 set S:=7272214036*1000000000000+1164689*F+3825793620000000*n+
   12468717120000000*j+116468850000000*r
 have hs:700271560000000*reg+1389966140000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-700271560000000*reg-1389966140000000*n3+700271560000000*reg+1389966140000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-700271560000000*reg-1389966140000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-700271560000000*reg-1389966140000000*n3) (b:=1000000000000) (by decide)
 unfold uug76S
 constructor<;>linarith only[eq,hd1,hd2]
/-- The uug76S already controls the number of active sites. -/
theorem uCHW76S {F n j r k reg n3 n1:ℕ} (h:RangeH7476S F n j r k reg n3 n1):
 F≤14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw76S F n j r reg n3 many).2
 omega
theorem uCC976S {F n j r k reg n3 n1 A:ℕ} (h:RangeH7476S F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    72452129282416162500000*(n1-j)+
    (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)*reg+
    (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)*n3 ≤
    3*(339828630+1)*100050*F+
    2500000*((3*(339828630+1)*10150*10151-10149*10150*10151)*n+
             (3*(339828630+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 2000 (uug76S F n j r reg n3+339828630*r+17180*k) 1048575)<
 Fintype.card (Col (uAAW76S F n j r reg n3)):=by
 have c:=columns (uAAW76S F n j r reg n3)
 simp only[uAAW76S] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=uAhw76S F n j r reg n3 h56
 have hcap:1048575*2000≤uug76S F n j r reg n3+339828630*r+17180*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2000 (uug76S F n j r reg n3+339828630*r+17180*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
variable {i:ℕ}
section
open ug2
section
theorem uBls76S {w n m v db dt du ix back j l g reg a h q F E boost:ℕ}
 (ps:uAZP76S ((w:ℤ)-5242874) n m v db dt du ix back j l g boost)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix≤1640000) (few:n≤15000)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:50*q+boost≤50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+30500*1476820+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+30500*(l+j)) (degree:db≤g+a):
 RangeH7476S F n j db (db+dt+ix) reg v m ∧
 5*uug76S F n j db reg v<E+5*(10150*l+20000*j+2000*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=uAhw76S F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug76S F n j db reg v:ℤ)+700271560000000*reg+1389966140000000*v ≤
   7272214036*1000000000000+1164689*F+3825793620000000*n+
   12468717120000000*j+116468850000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(uug76S F n j db reg v:ℤ)+1950*n+6000*((m-j:ℕ):ℤ)≤12100*1476820+322168000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+30500*1476820+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+30500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+boost≤50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(uug76S F n j db reg v:ℤ)<E+5*(10150*l+20000*j+2000*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg boost]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def uACR76S (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i) ∧ k=[y D i] ∧ (D.k i=2 ∨ D.k i=3 ∨ D.k i=1)
def u0l76S (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if uACR76S D v k ∧ 20000≤a.d.wt k then a.d.wt k-10000 else a.d.wt k
def urC76S (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0l76S a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0l76S
    split <;> omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem uA8d76S (D:ubN) (v:Option L) (k:List L):
 (a.urC76S D v).d.wt k ≤ a.d.wt k:=by
 change u0l76S a D v k≤a.d.wt k
 unfold u0l76S
 split <;> omega
theorem uCW676S (D:ubN) (v:Option L) (k:List L):
 (a.urC76S D v).mass60 k ≤ a.mass60 k:=by
 have h:=a.uA8d76S D v k
 unfold mass60 scale
 omega
theorem uBP276S (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.urC76S D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[←h]
 exact Finset.sum_le_sum (s:=a.pack60 i) fun k _=>a.uCW676S D v k
theorem uAVS76S {i:I} (hi:D.k i=2 ∨ D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:20000≤t):
 (a.urC76S D (some (x i))).mass60 [y D i]=scale (t-10000):=by
 have h:uACR76S D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0l76S a D (some (x i)) [y D i])=_
 rw[u0l76S,hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t76S {i:I} (hi:D.k i=1) (hw:40500≤a.d.wt [y D i]) :
 (a.urC76S D (some (x i))).mass60 [y D i]=scale (a.d.wt [y D i]-10000):=by
 have h:uACR76S D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l76S a D (some (x i)) [y D i])=_
 rw[u0l76S,ite_eq_left ⟨h,by omega⟩]
theorem oneH7476S (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (TriangleT ((a.urC76S D v).mass60 k) 339828630))≤3*(339828630+1)*100050*(a.d.wt k)^2:=by
 exact ((a.urC76S D v).sizeT_one 339828630 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d76S D v k) _))
theorem allH7476S (D:ubN) (v:Option L) :
 2500000*(6*(a.urC76S D v).uf3 339828630)≤3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7476S D v hj
theorem uDP376S (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.urC76S D v).mass60 k=12100):
 2500000*(6*(a.urC76S D v).uf3 339828630)+
  (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)≤
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC76S D v).mass60 j) 339828630)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7476S D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=uk8 12100 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB76S (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.urC76S D v).mass60 k=18000):
 2500000*(6*(a.urC76S D v).uf3 339828630)+
  (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)≤
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC76S D v).mass60 j) 339828630)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7476S D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=uk8 18000 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
/-- A live site of order one supplies a uniform saving even if its original
weight exceeds 40500.  At the endpoint the exact row count pays the cubic
term.  Beyond it, the extra quadratic saving already pays that term. -/
theorem uDPv76S (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500≤a.d.wt [y D i]):
 2500000*(6*(a.urC76S D (some (x i))).uf3 339828630)+72452129282416162500000≤
  3*(339828630+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.urC76S D v).mass60 k) 339828630))+72452129282416162500000≤
      3*(339828630+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.urC76S D (some (x i))).mass60 [y D i]) 339828630))+_≤_
  rw[a.uA8t76S hi hw]
  change 40500≤a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-10000)=b-2000:=by change scale (a.d.wt k-10000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6100 339828630 (by decide)
   rw[show (8100:ℕ)-2000=6100 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101≤b by omega)
   rw[hq,show 8101+q-2000=6101+q by omega]
   have h1:=uABs (6101+q) 339828630
   linarith only[h1, Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC76S D v).mass60 j) 339828630)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7476S D v (Finset.mem_of_mem_erase hj))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev dH7476S (v:Option L):uc7:=(b.d v).urC76S D v
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def us576S (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.dH7476S z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10150)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY76S (M:Finset L):
 ug2.billT 339828630 (b.us576S f h u₀ u₁ M)=
   (∑v∈places M,(b.dH7476S v).uf3 339828630)+
   Z₀.card*Fintype.card (TriangleT 10150 339828630)+
   ucL D t*Fintype.card (TriangleT 20000 339828630):=by
 rw[ug2.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.us576S f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7476S x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us576S f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10150:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.us576S f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.dH7476S x_1.val).mass60 x_2.val) 339828630))=
   ∑v∈places M,(b.dH7476S v).uf3 339828630:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.dH7476S v).uf3 339828630)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.dH7476S i.val).mass60 k) 339828630))
 rw[hL]
include w
theorem uDJ876S (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.dH7476S v).uf3 339828630))+
  (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)*(regular D).card+
  (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)*D.n3+
  72452129282416162500000*(ugf D t).card ≤
  3*(339828630+1)*100050*b.funds M:=by
 let Creg:=3*(339828630+1)*131218262500000+2500000*12099*12100*12101
 let C3:=3*(339828630+1)*190455000000000+2500000*17999*18000*18001
 let C1:ℕ:=72452129282416162500000
 let R1:=(ugf D t).image (fun i=>some (x i))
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
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.dH7476S v).uf3 339828630))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card≤_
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
  exact (b.d _).uDPv76S D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).uDP376S D (some (x i)) mi mw ((b.d (some (x i))).uAVS76S (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear * - hk3; omega))).1 hk3
   exact (b.d (some (x i))).uDQB76S D (some (x i)) mi mw ((b.d (some (x i))).uAVS76S (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).allH7476S D v
theorem uC9J76S (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:RangeH7476S (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW76S (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.billT B.T (b.us576S f h u₀ u₁ M)+
  Fintype.card (TriangleW 2000 (B.W+339828630*r.natDegree+17180*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC976S a (sumsR D)
 dsimp only[uAAW76S]
 rw[b.uBVY76S,zn]
 have sv:=b.uDJ876S w cl kcap
 have htn:=uk8 10150 339828630 (by decide)
 have htj:=uk8 20000 339828630 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 10150 339828630))+D.n0*((10150-1)*10150*(10150+1))=D.n0*(3*10150*(10150+1)*(339828630+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 10150 339828630))+D.n0*((10150-1)*10150*(10150+1))
      = D.n0*(6*Fintype.card (TriangleT 10150 339828630)+(10150-1)*10150*(10150+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 339828630))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(339828630+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 339828630))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 339828630)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear * - hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO576S
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.us576S f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS76S (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us576S,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,dH7476S,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx76S
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us576S f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 18000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS76S (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us576S,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,dH7476S,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp76S
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,6100≤k∧∃j,b.us576S f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.dH7476S (some (x i))).mass60 [y D i],by rw[dH7476S,uc7.uA8t76S _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us576S,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh76S (i:I) (hi:i∈Z₀):
 ∃j,b.us576S f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 10150:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD76S (i:I) (hi:i∈J60 D t):
 ∃j,b.us576S f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g76S (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.dH7476S v).credit i
theorem uDHs76S (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U) :
 b.reward M i ≤ b.u8g76S M i + 10000*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 10000 else 0)≤10000*good D P S t i Z₀:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward u8g76S
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.uACR76S D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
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
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.uACR76S D v k ∧ d.scored i k
 have count:Uv.card≤1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[x_inj (Option.some.inj (hu.symm.trans hl))]
 have lim:10000*Uv.card≤(if v∈V then 10000 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 10000,←smul_eq_mul,←Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)≤
  (∑k∈d.d.keys,if d.scored i k then uc7.u0l76S d D v k else 0)+_
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0l76S
 by_cases sc:d.scored i k <;> by_cases goal:uc7.uACR76S D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split) <;> omega
def u5k76S (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.dH7476S none).ugd i
 | some v=>(b.dH7476S (some v)).ugd i+ukJ T 10150 v+ukJ (J60 D t) 20000 v
theorem uCTO76S (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5k76S T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7476S (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k76S,uc7.ugd,uc7.pack60,d,ukJ,no] at h
theorem uBTF76S (M:Finset L)
 (h:RangeH7476S (b.funds M) D.n0 (ucL D t) r.natDegree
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
 have e:=uCHW76S h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
include w in
theorem uBjI76S (T:Finset I) (i:K):
 b.u8g76S M i+5*(10150*T.card+20000*ucL D t)≤
  5*(b.u5k76S T i none+∑v∈M,b.u5k76S T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.dH7476S v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.dH7476S v).ugd i)] at z
 change b.u8g76S M i≤_ at z
 simp only[u5k76S,Finset.sum_add_distrib,u47 _ w.grid]
 change _≤5*((b.dH7476S none).ugd i+
   ((∑v∈M,(b.dH7476S (some v)).ugd i)+10150*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev boxH7476S (M:Finset L):=uAAW76S (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem uBAg76S
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 (check:Meets (b.us576S f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5k76S T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7476S v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.dH7476S v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k76S,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=x_inj he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.uBP276S _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7476S (some (x m))).ugd i=0:=by
    apply uc7.uBP276S
    rw[dry]
    exact uc7.blank.zero_value (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP76S (N:Motion L (b.boxH7476S M)) (m:N.m=2000)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7476S M)→ L}
 (check:Meets (b.us576S f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7476S M).W<b.u8g76S M i+5*(10150*T.card+20000*ucL D t+2000*G.natDegree)):
 sectionValue c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5k76S T i)
  (fun x hx e=>ex x (b.uCTO76S T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg76S f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg76S f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI76S w T i
 rw[m]
 omega
end
section
def uARL76S (M:Finset L):Prop:=
 RangeH7476S (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf76S (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:AccountH7476S D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1476820≤good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.uARL76S M∧5*(b.boxH7476S M).W<b.u8g76S M i+5*(10150*l+20000*ucL D t+2000*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls76S (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.uAp3 a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 have sw:=b.uDHs76S (M:=M) a lowG hi
 clear * - er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def capH7476S (q:ℕ):CapWitness:=
 ⟨true,1231,10117648144,136,106,428139,12643557046,(if q=1 then 22759108038 else 39197527137),0,0⟩
theorem uBkc76S {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+1950*z0.card+6000*z1.card≤12100*1476820+322168000)
 (k0:∀i∈z0,10150≤v i) (k1:∀i∈z1,6100≤v i) (k2:∀i:I,i∉z0→i∉z1→12100≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6050:ℤ)*((T.card:ℤ)-1476820)≤322168000:=by
 have lb (i:I):12100≤v i+(if i∈z0 then 1950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 1950 else 0)≤1950*z0.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 1950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)≤6000*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem payH7476S {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.uARL76S M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤17180)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*339828630)
 (wt:ubm Q wY≤(b.boxH7476S M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10150≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6100≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉ugf D t→12100≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:ubm Q wY≤21500000000:=wt.trans (uBYN76S ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+1950*z0.card+6000*(ugf D t).card≤12100*1476820+322168000:=by
  rw[z0c]
  change ubm Q wY≤uug76S _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4579999999900000000*q):=
  SliceTicket.lineOrder Q 6050 17180 (q*339828630) 21500000000 322168000
   (capH7476S q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkc76S (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega

end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
def uug76T (F n j r reg n3:ℕ):ℕ:=
 (8646313542*1000000000000+1088771*F+4477454340000000*n+
  11354177810000000*j+2794570000000*r-
  377132240000000*reg-749001630000000*n3)/1000000000000
def uAAW76T (F n j r reg n3:ℕ):Box:=⟨1048575,uug76T F n j r reg n3,18378,364799000,by decide⟩
structure RangeH7476T (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10933
 many:reg+n3≤2097152
 joint1:j≤n1
 defic:uug76T F n j r reg n3+816*n+6000*(n1-j)≤12950*1476820+300036000
theorem uBYN76T {F n j r k reg n3 n1:ℕ} (h:RangeH7476T F n j r k reg n3 n1):uug76T F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem uAhw76T (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=uug76T F n j r reg n3
 1000000000000*L+377132240000000*reg+749001630000000*n3 ≤
   8646313542*1000000000000+1088771*F+4477454340000000*n+
   11354177810000000*j+2794570000000*r ∧
 8646313542*1000000000000+1088771*F+4477454340000000*n+
   11354177810000000*j+2794570000000*r <
   1000000000000*(L+1)+377132240000000*reg+749001630000000*n3:=by
 dsimp only
 set S:=8646313542*1000000000000+1088771*F+4477454340000000*n+
   11354177810000000*j+2794570000000*r
 have hs:377132240000000*reg+749001630000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-377132240000000*reg-749001630000000*n3+377132240000000*reg+749001630000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-377132240000000*reg-749001630000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-377132240000000*reg-749001630000000*n3) (b:=1000000000000) (by decide)
 unfold uug76T
 constructor<;>linarith only[eq,hd1,hd2]
/-- The uug76T already controls the number of active sites. -/
theorem uCHW76T {F n j r k reg n3 n1:ℕ} (h:RangeH7476T F n j r k reg n3 n1):
 F≤14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw76T F n j r reg n3 many).2
 omega
theorem uCC976T {F n j r k reg n3 n1 A:ℕ} (h:RangeH7476T F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    47424768665757787500000*(n1-j)+
    (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)*reg+
    (3*(364799000+1)*112146625000000+2500000*18849*18850*18851)*n3 ≤
    3*(364799000+1)*100050*F+
    2500000*((3*(364799000+1)*12134*12135-12133*12134*12135)*n+
             (3*(364799000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 320 (uug76T F n j r reg n3+364799000*r+18378*k) 1048575)<
 Fintype.card (Col (uAAW76T F n j r reg n3)):=by
 have c:=columns (uAAW76T F n j r reg n3)
 simp only[uAAW76T] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=uAhw76T F n j r reg n3 h56
 have hcap:1048575*320≤uug76T F n j r reg n3+364799000*r+18378*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 320 (uug76T F n j r reg n3+364799000*r+18378*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
variable {i:ℕ}
section
open ug2
section
theorem uBls76T {w n m v db dt du ix back j l g reg a h q F E boost:ℕ}
 (ps:uAZP76T ((w:ℤ)-5242874) n m v db dt du ix back j l g boost)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix≤1640000) (few:n≤15000)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:50*q+boost≤50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+34750*1476820+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+34750*(l+j)) (degree:db≤g+a):
 RangeH7476T F n j db (db+dt+ix) reg v m ∧
 5*uug76T F n j db reg v<E+5*(12134*l+20000*j+320*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=uAhw76T F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug76T F n j db reg v:ℤ)+377132240000000*reg+749001630000000*v ≤
   8646313542*1000000000000+1088771*F+4477454340000000*n+
   11354177810000000*j+2794570000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(uug76T F n j db reg v:ℤ)+816*n+6000*((m-j:ℕ):ℤ)≤12950*1476820+300036000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+34750*1476820+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+34750*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+boost≤50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(uug76T F n j db reg v:ℤ)<E+5*(12134*l+20000*j+320*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg boost]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def uACR76T (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i) ∧ k=[y D i] ∧ (D.k i=2 ∨ D.k i=3 ∨ D.k i=1)
def u0l76T (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if uACR76T D v k ∧ 15750≤a.d.wt k then a.d.wt k-5750 else a.d.wt k
def urC76T (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0l76T a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0l76T
    split <;> omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem uA8d76T (D:ubN) (v:Option L) (k:List L):
 (a.urC76T D v).d.wt k ≤ a.d.wt k:=by
 change u0l76T a D v k≤a.d.wt k
 unfold u0l76T
 split <;> omega
theorem uCW676T (D:ubN) (v:Option L) (k:List L):
 (a.urC76T D v).mass60 k ≤ a.mass60 k:=by
 have h:=a.uA8d76T D v k
 unfold mass60 scale
 omega
theorem uBP276T (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.urC76T D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[←h]
 exact Finset.sum_le_sum (s:=a.pack60 i) fun k _=>a.uCW676T D v k
theorem uAVS76T {i:I} (hi:D.k i=2 ∨ D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:15750≤t):
 (a.urC76T D (some (x i))).mass60 [y D i]=scale (t-5750):=by
 have h:uACR76T D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0l76T a D (some (x i)) [y D i])=_
 rw[u0l76T,hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t76T {i:I} (hi:D.k i=1) (hw:40500≤a.d.wt [y D i]) :
 (a.urC76T D (some (x i))).mass60 [y D i]=scale (a.d.wt [y D i]-5750):=by
 have h:uACR76T D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l76T a D (some (x i)) [y D i])=_
 rw[u0l76T,ite_eq_left ⟨h,by omega⟩]
theorem oneH7476T (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (TriangleT ((a.urC76T D v).mass60 k) 364799000))≤3*(364799000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.urC76T D v).sizeT_one 364799000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d76T D v k) _))
theorem allH7476T (D:ubN) (v:Option L) :
 2500000*(6*(a.urC76T D v).uf3 364799000)≤3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7476T D v hj
theorem uDP376T (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.urC76T D v).mass60 k=12950):
 2500000*(6*(a.urC76T D v).uf3 364799000)+
  (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)≤
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC76T D v).mass60 j) 364799000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7476T D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=uk8 12950 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB76T (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.urC76T D v).mass60 k=18850):
 2500000*(6*(a.urC76T D v).uf3 364799000)+
  (3*(364799000+1)*112146625000000+2500000*18849*18850*18851)≤
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC76T D v).mass60 j) 364799000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7476T D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=uk8 18850 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
/-- A live site of order one supplies a uniform saving even if its original
weight exceeds 40500.  At the endpoint the exact row count pays the cubic
term.  Beyond it, the extra quadratic saving already pays that term. -/
theorem uDPv76T (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500≤a.d.wt [y D i]):
 2500000*(6*(a.urC76T D (some (x i))).uf3 364799000)+47424768665757787500000≤
  3*(364799000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.urC76T D v).mass60 k) 364799000))+47424768665757787500000≤
      3*(364799000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.urC76T D (some (x i))).mass60 [y D i]) 364799000))+_≤_
  rw[a.uA8t76T hi hw]
  change 40500≤a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-5750)=b-1150:=by change scale (a.d.wt k-5750)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6950 364799000 (by decide)
   rw[show (8100:ℕ)-1150=6950 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101≤b by omega)
   rw[hq,show 8101+q-1150=6951+q by omega]
   have h1:=uABs (6951+q) 364799000
   linarith only[h1, Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC76T D v).mass60 j) 364799000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7476T D v (Finset.mem_of_mem_erase hj))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev dH7476T (v:Option L):uc7:=(b.d v).urC76T D v
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def us576T (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.dH7476T z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 12134)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY76T (M:Finset L):
 ug2.billT 364799000 (b.us576T f h u₀ u₁ M)=
   (∑v∈places M,(b.dH7476T v).uf3 364799000)+
   Z₀.card*Fintype.card (TriangleT 12134 364799000)+
   ucL D t*Fintype.card (TriangleT 20000 364799000):=by
 rw[ug2.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.us576T f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7476T x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us576T f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=12134:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.us576T f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.dH7476T x_1.val).mass60 x_2.val) 364799000))=
   ∑v∈places M,(b.dH7476T v).uf3 364799000:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.dH7476T v).uf3 364799000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.dH7476T i.val).mass60 k) 364799000))
 rw[hL]
include w
theorem uDJ876T (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.dH7476T v).uf3 364799000))+
  (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)*(regular D).card+
  (3*(364799000+1)*112146625000000+2500000*18849*18850*18851)*D.n3+
  47424768665757787500000*(ugf D t).card ≤
  3*(364799000+1)*100050*b.funds M:=by
 let Creg:=3*(364799000+1)*77984887500000+2500000*12949*12950*12951
 let C3:=3*(364799000+1)*112146625000000+2500000*18849*18850*18851
 let C1:ℕ:=47424768665757787500000
 let R1:=(ugf D t).image (fun i=>some (x i))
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
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.dH7476T v).uf3 364799000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card≤_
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
  exact (b.d _).uDPv76T D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).uDP376T D (some (x i)) mi mw ((b.d (some (x i))).uAVS76T (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear * - hk3; omega))).1 hk3
   exact (b.d (some (x i))).uDQB76T D (some (x i)) mi mw ((b.d (some (x i))).uAVS76T (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).allH7476T D v
theorem uC9J76T (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:RangeH7476T (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW76T (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.billT B.T (b.us576T f h u₀ u₁ M)+
  Fintype.card (TriangleW 320 (B.W+364799000*r.natDegree+18378*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC976T a (sumsR D)
 dsimp only[uAAW76T]
 rw[b.uBVY76T,zn]
 have sv:=b.uDJ876T w cl kcap
 have htn:=uk8 12134 364799000 (by decide)
 have htj:=uk8 20000 364799000 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 12134 364799000))+D.n0*((12134-1)*12134*(12134+1))=D.n0*(3*12134*(12134+1)*(364799000+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 12134 364799000))+D.n0*((12134-1)*12134*(12134+1))
      = D.n0*(6*Fintype.card (TriangleT 12134 364799000)+(12134-1)*12134*(12134+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 364799000))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(364799000+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 364799000))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 364799000)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear * - hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO576T
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.us576T f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12950:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS76T (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us576T,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,dH7476T,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx76T
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us576T f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 18850:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS76T (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us576T,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,dH7476T,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp76T
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,6950≤k∧∃j,b.us576T f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.dH7476T (some (x i))).mass60 [y D i],by rw[dH7476T,uc7.uA8t76T _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us576T,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh76T (i:I) (hi:i∈Z₀):
 ∃j,b.us576T f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12134:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD76T (i:I) (hi:i∈J60 D t):
 ∃j,b.us576T f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g76T (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.dH7476T v).credit i
theorem uDHs76T (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U) :
 b.reward M i ≤ b.u8g76T M i + 5750*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 5750 else 0)≤5750*good D P S t i Z₀:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward u8g76T
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.uACR76T D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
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
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.uACR76T D v k ∧ d.scored i k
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
  (∑k∈d.d.keys,if d.scored i k then uc7.u0l76T d D v k else 0)+_
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0l76T
 by_cases sc:d.scored i k <;> by_cases goal:uc7.uACR76T D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split) <;> omega
def u5k76T (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.dH7476T none).ugd i
 | some v=>(b.dH7476T (some v)).ugd i+ukJ T 12134 v+ukJ (J60 D t) 20000 v
theorem uCTO76T (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5k76T T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7476T (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k76T,uc7.ugd,uc7.pack60,d,ukJ,no] at h
theorem uBTF76T (M:Finset L)
 (h:RangeH7476T (b.funds M) D.n0 (ucL D t) r.natDegree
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
 have e:=uCHW76T h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
include w in
theorem uBjI76T (T:Finset I) (i:K):
 b.u8g76T M i+5*(12134*T.card+20000*ucL D t)≤
  5*(b.u5k76T T i none+∑v∈M,b.u5k76T T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.dH7476T v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.dH7476T v).ugd i)] at z
 change b.u8g76T M i≤_ at z
 simp only[u5k76T,Finset.sum_add_distrib,u47 _ w.grid]
 change _≤5*((b.dH7476T none).ugd i+
   ((∑v∈M,(b.dH7476T (some v)).ugd i)+12134*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev boxH7476T (M:Finset L):=uAAW76T (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem uBAg76T
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 (check:Meets (b.us576T f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5k76T T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7476T v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.dH7476T v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k76T,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=x_inj he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.uBP276T _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7476T (some (x m))).ugd i=0:=by
    apply uc7.uBP276T
    rw[dry]
    exact uc7.blank.zero_value (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP76T (N:Motion L (b.boxH7476T M)) (m:N.m=320)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7476T M)→ L}
 (check:Meets (b.us576T f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7476T M).W<b.u8g76T M i+5*(12134*T.card+20000*ucL D t+320*G.natDegree)):
 sectionValue c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5k76T T i)
  (fun x hx e=>ex x (b.uCTO76T T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg76T f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg76T f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI76T w T i
 rw[m]
 omega
end
section
def uARL76T (M:Finset L):Prop:=
 RangeH7476T (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf76T (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:AccountH7476T D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1476820≤good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.uARL76T M∧5*(b.boxH7476T M).W<b.u8g76T M i+5*(12134*l+20000*ucL D t+320*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls76T (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.uAp3 a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 have sw:=b.uDHs76T (M:=M) a lowG hi
 clear * - er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def capH7476T (q:ℕ):CapWitness:=
 ⟨true,1147,9828572482,140,113,428132,11776476672,(if q=1 then 21602952002 else 37318755251),0,0⟩
theorem uBkc76T {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+816*z0.card+6000*z1.card≤12950*1476820+300036000)
 (k0:∀i∈z0,12134≤v i) (k1:∀i∈z1,6950≤v i) (k2:∀i:I,i∉z0→i∉z1→12950≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6475:ℤ)*((T.card:ℤ)-1476820)≤300036000:=by
 have lb (i:I):12950≤v i+(if i∈z0 then 816 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 816 else 0)≤816*z0.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 816 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)≤6000*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem payH7476T {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.uARL76T M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤18378)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*364799000)
 (wt:ubm Q wY≤(b.boxH7476T M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,12134≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6950≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉ugf D t→12950≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:ubm Q wY≤21500000000:=wt.trans (uBYN76T ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+816*z0.card+6000*(ugf D t).card≤12950*1476820+300036000:=by
  rw[z0c]
  change ubm Q wY≤uug76T _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4579999999900000000*q):=
  SliceTicket.lineOrder Q 6475 18378 (q*364799000) 21500000000 300036000
   (capH7476T q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkc76T (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega

end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
def uug76V (F n j r reg n3:ℕ):ℕ:=
 (7272211755*1000000000000+1164689*F+4568740160000000*n+
  12468712910000000*j+1683300000000*r-
  700271320000000*reg-1389965670000000*n3)/1000000000000
def uAAW76V (F n j r reg n3:ℕ):Box:=⟨1048575,uug76V F n j r reg n3,17180,339828630,by decide⟩
structure RangeH7476V (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10933
 many:reg+n3≤2097152
 joint1:j≤n1
 defic:uug76V F n j r reg n3+762*n+6000*(n1-j)≤12100*1476820+322168000
theorem uBYN76V {F n j r k reg n3 n1:ℕ} (h:RangeH7476V F n j r k reg n3 n1):uug76V F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem uAhw76V (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=uug76V F n j r reg n3
 1000000000000*L+700271320000000*reg+1389965670000000*n3 ≤
   7272211755*1000000000000+1164689*F+4568740160000000*n+
   12468712910000000*j+1683300000000*r ∧
 7272211755*1000000000000+1164689*F+4568740160000000*n+
   12468712910000000*j+1683300000000*r <
   1000000000000*(L+1)+700271320000000*reg+1389965670000000*n3:=by
 dsimp only
 set S:=7272211755*1000000000000+1164689*F+4568740160000000*n+
   12468712910000000*j+1683300000000*r
 have hs:700271320000000*reg+1389965670000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-700271320000000*reg-1389965670000000*n3+700271320000000*reg+1389965670000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-700271320000000*reg-1389965670000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-700271320000000*reg-1389965670000000*n3) (b:=1000000000000) (by decide)
 unfold uug76V
 constructor<;>linarith only[eq,hd1,hd2]
/-- The uug76V already controls the number of active sites. -/
theorem uCHW76V {F n j r k reg n3 n1:ℕ} (h:RangeH7476V F n j r k reg n3 n1):
 F≤14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw76V F n j r reg n3 many).2
 omega
theorem uCC976V {F n j r k reg n3 n1 A:ℕ} (h:RangeH7476V F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    72452129282416162500000*(n1-j)+
    (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)*reg+
    (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)*n3 ≤
    3*(339828630+1)*100050*F+
    2500000*((3*(339828630+1)*11338*11339-11337*11338*11339)*n+
             (3*(339828630+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 240 (uug76V F n j r reg n3+339828630*r+17180*k) 1048575)<
 Fintype.card (Col (uAAW76V F n j r reg n3)):=by
 have c:=columns (uAAW76V F n j r reg n3)
 simp only[uAAW76V] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=uAhw76V F n j r reg n3 h56
 have hcap:1048575*240≤uug76V F n j r reg n3+339828630*r+17180*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 240 (uug76V F n j r reg n3+339828630*r+17180*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
variable {i:ℕ}
section
open ug2
section
theorem uBls76V {w n m v db dt du ix back j l g reg a h q F E boost:ℕ}
 (ps:uAZP76V ((w:ℤ)-5242874) n m v db dt du ix back j l g boost)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix≤1640000) (few:n≤15000)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:50*q+boost≤50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+30500*1476820+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+30500*(l+j)) (degree:db≤g+a):
 RangeH7476V F n j db (db+dt+ix) reg v m ∧
 5*uug76V F n j db reg v<E+5*(11338*l+20000*j+240*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=uAhw76V F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug76V F n j db reg v:ℤ)+700271320000000*reg+1389965670000000*v ≤
   7272211755*1000000000000+1164689*F+4568740160000000*n+
   12468712910000000*j+1683300000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(uug76V F n j db reg v:ℤ)+762*n+6000*((m-j:ℕ):ℤ)≤12100*1476820+322168000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+30500*1476820+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+30500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+boost≤50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(uug76V F n j db reg v:ℤ)<E+5*(11338*l+20000*j+240*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg boost]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def uACR76V (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i) ∧ k=[y D i] ∧ (D.k i=2 ∨ D.k i=3 ∨ D.k i=1)
def u0l76V (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if uACR76V D v k ∧ 20000≤a.d.wt k then a.d.wt k-10000 else a.d.wt k
def urC76V (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0l76V a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0l76V
    split <;> omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem uA8d76V (D:ubN) (v:Option L) (k:List L):
 (a.urC76V D v).d.wt k ≤ a.d.wt k:=by
 change u0l76V a D v k≤a.d.wt k
 unfold u0l76V
 split <;> omega
theorem uCW676V (D:ubN) (v:Option L) (k:List L):
 (a.urC76V D v).mass60 k ≤ a.mass60 k:=by
 have h:=a.uA8d76V D v k
 unfold mass60 scale
 omega
theorem uBP276V (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.urC76V D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[←h]
 exact Finset.sum_le_sum (s:=a.pack60 i) fun k _=>a.uCW676V D v k
theorem uAVS76V {i:I} (hi:D.k i=2 ∨ D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:20000≤t):
 (a.urC76V D (some (x i))).mass60 [y D i]=scale (t-10000):=by
 have h:uACR76V D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0l76V a D (some (x i)) [y D i])=_
 rw[u0l76V,hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t76V {i:I} (hi:D.k i=1) (hw:40500≤a.d.wt [y D i]) :
 (a.urC76V D (some (x i))).mass60 [y D i]=scale (a.d.wt [y D i]-10000):=by
 have h:uACR76V D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l76V a D (some (x i)) [y D i])=_
 rw[u0l76V,ite_eq_left ⟨h,by omega⟩]
theorem oneH7476V (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (TriangleT ((a.urC76V D v).mass60 k) 339828630))≤3*(339828630+1)*100050*(a.d.wt k)^2:=by
 exact ((a.urC76V D v).sizeT_one 339828630 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d76V D v k) _))
theorem allH7476V (D:ubN) (v:Option L) :
 2500000*(6*(a.urC76V D v).uf3 339828630)≤3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7476V D v hj
theorem uDP376V (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.urC76V D v).mass60 k=12100):
 2500000*(6*(a.urC76V D v).uf3 339828630)+
  (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)≤
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC76V D v).mass60 j) 339828630)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7476V D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=uk8 12100 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB76V (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.urC76V D v).mass60 k=18000):
 2500000*(6*(a.urC76V D v).uf3 339828630)+
  (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)≤
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC76V D v).mass60 j) 339828630)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7476V D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=uk8 18000 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
/-- A live site of order one supplies a uniform saving even if its original
weight exceeds 40500.  At the endpoint the exact row count pays the cubic
term.  Beyond it, the extra quadratic saving already pays that term. -/
theorem uDPv76V (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500≤a.d.wt [y D i]):
 2500000*(6*(a.urC76V D (some (x i))).uf3 339828630)+72452129282416162500000≤
  3*(339828630+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.urC76V D v).mass60 k) 339828630))+72452129282416162500000≤
      3*(339828630+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.urC76V D (some (x i))).mass60 [y D i]) 339828630))+_≤_
  rw[a.uA8t76V hi hw]
  change 40500≤a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-10000)=b-2000:=by change scale (a.d.wt k-10000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6100 339828630 (by decide)
   rw[show (8100:ℕ)-2000=6100 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101≤b by omega)
   rw[hq,show 8101+q-2000=6101+q by omega]
   have h1:=uABs (6101+q) 339828630
   linarith only[h1, Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC76V D v).mass60 j) 339828630)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7476V D v (Finset.mem_of_mem_erase hj))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev dH7476V (v:Option L):uc7:=(b.d v).urC76V D v
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def us576V (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.dH7476V z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 11338)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY76V (M:Finset L):
 ug2.billT 339828630 (b.us576V f h u₀ u₁ M)=
   (∑v∈places M,(b.dH7476V v).uf3 339828630)+
   Z₀.card*Fintype.card (TriangleT 11338 339828630)+
   ucL D t*Fintype.card (TriangleT 20000 339828630):=by
 rw[ug2.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.us576V f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7476V x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us576V f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=11338:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.us576V f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.dH7476V x_1.val).mass60 x_2.val) 339828630))=
   ∑v∈places M,(b.dH7476V v).uf3 339828630:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.dH7476V v).uf3 339828630)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.dH7476V i.val).mass60 k) 339828630))
 rw[hL]
include w
theorem uDJ876V (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.dH7476V v).uf3 339828630))+
  (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)*(regular D).card+
  (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)*D.n3+
  72452129282416162500000*(ugf D t).card ≤
  3*(339828630+1)*100050*b.funds M:=by
 let Creg:=3*(339828630+1)*131218262500000+2500000*12099*12100*12101
 let C3:=3*(339828630+1)*190455000000000+2500000*17999*18000*18001
 let C1:ℕ:=72452129282416162500000
 let R1:=(ugf D t).image (fun i=>some (x i))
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
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.dH7476V v).uf3 339828630))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card≤_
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
  exact (b.d _).uDPv76V D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).uDP376V D (some (x i)) mi mw ((b.d (some (x i))).uAVS76V (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear * - hk3; omega))).1 hk3
   exact (b.d (some (x i))).uDQB76V D (some (x i)) mi mw ((b.d (some (x i))).uAVS76V (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).allH7476V D v
theorem uC9J76V (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:RangeH7476V (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW76V (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.billT B.T (b.us576V f h u₀ u₁ M)+
  Fintype.card (TriangleW 240 (B.W+339828630*r.natDegree+17180*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC976V a (sumsR D)
 dsimp only[uAAW76V]
 rw[b.uBVY76V,zn]
 have sv:=b.uDJ876V w cl kcap
 have htn:=uk8 11338 339828630 (by decide)
 have htj:=uk8 20000 339828630 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 11338 339828630))+D.n0*((11338-1)*11338*(11338+1))=D.n0*(3*11338*(11338+1)*(339828630+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 11338 339828630))+D.n0*((11338-1)*11338*(11338+1))
      = D.n0*(6*Fintype.card (TriangleT 11338 339828630)+(11338-1)*11338*(11338+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 339828630))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(339828630+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 339828630))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 339828630)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear * - hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO576V
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.us576V f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS76V (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us576V,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,dH7476V,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx76V
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us576V f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 18000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS76V (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us576V,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,dH7476V,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp76V
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,6100≤k∧∃j,b.us576V f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.dH7476V (some (x i))).mass60 [y D i],by rw[dH7476V,uc7.uA8t76V _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us576V,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh76V (i:I) (hi:i∈Z₀):
 ∃j,b.us576V f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 11338:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD76V (i:I) (hi:i∈J60 D t):
 ∃j,b.us576V f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g76V (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.dH7476V v).credit i
theorem uDHs76V (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U) :
 b.reward M i ≤ b.u8g76V M i + 10000*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 10000 else 0)≤10000*good D P S t i Z₀:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward u8g76V
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.uACR76V D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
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
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.uACR76V D v k ∧ d.scored i k
 have count:Uv.card≤1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[x_inj (Option.some.inj (hu.symm.trans hl))]
 have lim:10000*Uv.card≤(if v∈V then 10000 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 10000,←smul_eq_mul,←Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)≤
  (∑k∈d.d.keys,if d.scored i k then uc7.u0l76V d D v k else 0)+_
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0l76V
 by_cases sc:d.scored i k <;> by_cases goal:uc7.uACR76V D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split) <;> omega
def u5k76V (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.dH7476V none).ugd i
 | some v=>(b.dH7476V (some v)).ugd i+ukJ T 11338 v+ukJ (J60 D t) 20000 v
theorem uCTO76V (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5k76V T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7476V (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k76V,uc7.ugd,uc7.pack60,d,ukJ,no] at h
theorem uBTF76V (M:Finset L)
 (h:RangeH7476V (b.funds M) D.n0 (ucL D t) r.natDegree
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
 have e:=uCHW76V h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
include w in
theorem uBjI76V (T:Finset I) (i:K):
 b.u8g76V M i+5*(11338*T.card+20000*ucL D t)≤
  5*(b.u5k76V T i none+∑v∈M,b.u5k76V T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.dH7476V v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.dH7476V v).ugd i)] at z
 change b.u8g76V M i≤_ at z
 simp only[u5k76V,Finset.sum_add_distrib,u47 _ w.grid]
 change _≤5*((b.dH7476V none).ugd i+
   ((∑v∈M,(b.dH7476V (some v)).ugd i)+11338*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev boxH7476V (M:Finset L):=uAAW76V (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem uBAg76V
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 (check:Meets (b.us576V f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5k76V T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7476V v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.dH7476V v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k76V,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=x_inj he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.uBP276V _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7476V (some (x m))).ugd i=0:=by
    apply uc7.uBP276V
    rw[dry]
    exact uc7.blank.zero_value (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP76V (N:Motion L (b.boxH7476V M)) (m:N.m=240)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7476V M)→ L}
 (check:Meets (b.us576V f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7476V M).W<b.u8g76V M i+5*(11338*T.card+20000*ucL D t+240*G.natDegree)):
 sectionValue c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5k76V T i)
  (fun x hx e=>ex x (b.uCTO76V T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg76V f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg76V f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI76V w T i
 rw[m]
 omega
end
section
def uARL76V (M:Finset L):Prop:=
 RangeH7476V (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf76V (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:AccountH7476V D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1476820≤good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.uARL76V M∧5*(b.boxH7476V M).W<b.u8g76V M i+5*(11338*l+20000*ucL D t+240*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls76V (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.uAp3 a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 have sw:=b.uDHs76V (M:=M) a lowG hi
 clear * - er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def capH7476V (q:ℕ):CapWitness:=
 ⟨true,1231,10117648144,136,106,428139,12643557046,(if q=1 then 22759108038 else 39197527137),0,0⟩
theorem uBkc76V {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+762*z0.card+6000*z1.card≤12100*1476820+322168000)
 (k0:∀i∈z0,11338≤v i) (k1:∀i∈z1,6100≤v i) (k2:∀i:I,i∉z0→i∉z1→12100≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6050:ℤ)*((T.card:ℤ)-1476820)≤322168000:=by
 have lb (i:I):12100≤v i+(if i∈z0 then 762 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 762 else 0)≤762*z0.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 762 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)≤6000*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem payH7476V {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.uARL76V M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤17180)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*339828630)
 (wt:ubm Q wY≤(b.boxH7476V M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,11338≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6100≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉ugf D t→12100≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:ubm Q wY≤21500000000:=wt.trans (uBYN76V ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+762*z0.card+6000*(ugf D t).card≤12100*1476820+322168000:=by
  rw[z0c]
  change ubm Q wY≤uug76V _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4579999999900000000*q):=
  SliceTicket.lineOrder Q 6050 17180 (q*339828630) 21500000000 322168000
   (capH7476V q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkc76V (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega

end
end udI.Ledger
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
def uug76W (F n j r reg n3:ℕ):ℕ:=
 (7827612244*1000000000000+1133482*F+3803580880000000*n+
  12010229480000000*j+113348200000000*r-
  562552530000000*reg-1116791150000000*n3)/1000000000000
def uAAW76W (F n j r reg n3:ℕ):Box:=⟨1048575,uug76W F n j r reg n3,17653,364799000,by decide⟩
structure RangeH7476W (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10933
 many:reg+n3≤2097152
 joint1:j≤n1
 defic:uug76W F n j r reg n3+1950*n+6000*(n1-j)≤12450*1476820+300036000
theorem uBYN76W {F n j r k reg n3 n1:ℕ} (h:RangeH7476W F n j r k reg n3 n1):uug76W F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem uAhw76W (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=uug76W F n j r reg n3
 1000000000000*L+562552530000000*reg+1116791150000000*n3 ≤
   7827612244*1000000000000+1133482*F+3803580880000000*n+
   12010229480000000*j+113348200000000*r ∧
 7827612244*1000000000000+1133482*F+3803580880000000*n+
   12010229480000000*j+113348200000000*r <
   1000000000000*(L+1)+562552530000000*reg+1116791150000000*n3:=by
 dsimp only
 set S:=7827612244*1000000000000+1133482*F+3803580880000000*n+
   12010229480000000*j+113348200000000*r
 have hs:562552530000000*reg+1116791150000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-562552530000000*reg-1116791150000000*n3+562552530000000*reg+1116791150000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-562552530000000*reg-1116791150000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-562552530000000*reg-1116791150000000*n3) (b:=1000000000000) (by decide)
 unfold uug76W
 constructor<;>linarith only[eq,hd1,hd2]
/-- The uug76W already controls the number of active sites. -/
theorem uCHW76W {F n j r k reg n3 n1:ℕ} (h:RangeH7476W F n j r k reg n3 n1):
 F≤14000000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhw76W F n j r reg n3 many).2
 omega
theorem uCC976W {F n j r k reg n3 n1 A:ℕ} (h:RangeH7476W F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    65757118046637787500000*(n1-j)+
    (3*(364799000+1)*109736137500000+2500000*12449*12450*12451)*reg+
    (3*(364799000+1)*158647875000000+2500000*18349*18350*18351)*n3 ≤
    3*(364799000+1)*100050*F+
    2500000*((3*(364799000+1)*10500*10501-10499*10500*10501)*n+
             (3*(364799000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 2000 (uug76W F n j r reg n3+364799000*r+17653*k) 1048575)<
 Fintype.card (Col (uAAW76W F n j r reg n3)):=by
 have c:=columns (uAAW76W F n j r reg n3)
 simp only[uAAW76W] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=uAhw76W F n j r reg n3 h56
 have hcap:1048575*2000≤uug76W F n j r reg n3+364799000*r+17653*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2000 (uug76W F n j r reg n3+364799000*r+17653*k) 1048575 hcap
 have hj:n1-j+j=n1:=Nat.sub_add_cancel h7
 linarith only[c,mw,a,hhi,h4,hj,shape]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 850000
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
variable {i:ℕ}
section
open ug2
section
theorem uBls76W {w n m v db dt du ix back j l g reg a h q F E boost:ℕ}
 (ps:uAZP76W ((w:ℤ)-5242874) n m v db dt du ix back j l g boost)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+230*dt+90*n+183*ix≤1640000) (few:n≤15000)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:50*q+boost≤50*dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+32250*1476820+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+32250*(l+j)) (degree:db≤g+a):
 RangeH7476W F n j db (db+dt+ix) reg v m ∧
 5*uug76W F n j db reg v<E+5*(10500*l+20000*j+2000*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=uAhw76W F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(uug76W F n j db reg v:ℤ)+562552530000000*reg+1116791150000000*v ≤
   7827612244*1000000000000+1133482*F+3803580880000000*n+
   12010229480000000*j+113348200000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(uug76W F n j db reg v:ℤ)+1950*n+6000*((m-j:ℕ):ℤ)≤12450*1476820+300036000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+32250*1476820+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+32250*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:50*(q:ℤ)+boost≤50*dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(uug76W F n j db reg v:ℤ)<E+5*(10500*l+20000*j+2000*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ,Int.natCast_nonneg boost]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def uACR76W (D:ubN) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i) ∧ k=[y D i] ∧ (D.k i=2 ∨ D.k i=3 ∨ D.k i=1)
def u0l76W (a:uc7) (D:ubN) (v:Option L) (k:List L):ℕ:=
 if uACR76W D v k ∧ 18250≤a.d.wt k then a.d.wt k-8250 else a.d.wt k
def urC76W (a:uc7) (D:ubN) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0l76W a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0l76W
    split <;> omega⟩,a.live,a.word⟩
variable (a:uc7)
theorem uA8d76W (D:ubN) (v:Option L) (k:List L):
 (a.urC76W D v).d.wt k ≤ a.d.wt k:=by
 change u0l76W a D v k≤a.d.wt k
 unfold u0l76W
 split <;> omega
theorem uCW676W (D:ubN) (v:Option L) (k:List L):
 (a.urC76W D v).mass60 k ≤ a.mass60 k:=by
 have h:=a.uA8d76W D v k
 unfold mass60 scale
 omega
theorem uBP276W (D:ubN) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.urC76W D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[←h]
 exact Finset.sum_le_sum (s:=a.pack60 i) fun k _=>a.uCW676W D v k
theorem uAVS76W {i:I} (hi:D.k i=2 ∨ D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:18250≤t):
 (a.urC76W D (some (x i))).mass60 [y D i]=scale (t-8250):=by
 have h:uACR76W D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0l76W a D (some (x i)) [y D i])=_
 rw[u0l76W,hw,ite_eq_left ⟨h,ht⟩]
theorem uA8t76W {i:I} (hi:D.k i=1) (hw:40500≤a.d.wt [y D i]) :
 (a.urC76W D (some (x i))).mass60 [y D i]=scale (a.d.wt [y D i]-8250):=by
 have h:uACR76W D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l76W a D (some (x i)) [y D i])=_
 rw[u0l76W,ite_eq_left ⟨h,by omega⟩]
theorem oneH7476W (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) :
 2500000*(6*Fintype.card (TriangleT ((a.urC76W D v).mass60 k) 364799000))≤3*(364799000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.urC76W D v).sizeT_one 364799000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.uA8d76W D v k) _))
theorem allH7476W (D:ubN) (v:Option L) :
 2500000*(6*(a.urC76W D v).uf3 364799000)≤3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.oneH7476W D v hj
theorem uDP376W (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.urC76W D v).mass60 k=12450):
 2500000*(6*(a.urC76W D v).uf3 364799000)+
  (3*(364799000+1)*109736137500000+2500000*12449*12450*12451)≤
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC76W D v).mass60 j) 364799000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7476W D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=uk8 12450 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDQB76W (D:ubN) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.urC76W D v).mass60 k=18350):
 2500000*(6*(a.urC76W D v).uf3 364799000)+
  (3*(364799000+1)*158647875000000+2500000*18349*18350*18351)≤
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC76W D v).mass60 j) 364799000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.oneH7476W D v (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have htri:=uk8 18350 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
/-- A live site of order one supplies a uniform saving even if its original
weight exceeds 40500.  At the endpoint the exact row count pays the cubic
term.  Beyond it, the extra quadratic saving already pays that term. -/
theorem uDPv76W (D:ubN) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500≤a.d.wt [y D i]):
 2500000*(6*(a.urC76W D (some (x i))).uf3 364799000)+65757118046637787500000≤
  3*(364799000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (TriangleT ((a.urC76W D v).mass60 k) 364799000))+65757118046637787500000≤
      3*(364799000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (TriangleT ((a.urC76W D (some (x i))).mass60 [y D i]) 364799000))+_≤_
  rw[a.uA8t76W hi hw]
  change 40500≤a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-8250)=b-1650:=by change scale (a.d.wt k-8250)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  ·rw[heq]
   have ht:=uk8 6450 364799000 (by decide)
   rw[show (8100:ℕ)-1650=6450 by decide]
   linarith only[ht]
  ·obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101≤b by omega)
   rw[hq,show 8101+q-1650=6451+q by omega]
   have h1:=uABs (6451+q) 364799000
   linarith only[h1, Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 Deck.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (TriangleT ((a.urC76W D v).mass60 j) 364799000)))+_≤_
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.oneH7476W D v (Finset.mem_of_mem_erase hj))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
abbrev dH7476W (v:Option L):uc7:=(b.d v).urC76W D v
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def us576W (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.dH7476W z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 10500)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVY76W (M:Finset L):
 ug2.billT 364799000 (b.us576W f h u₀ u₁ M)=
   (∑v∈places M,(b.dH7476W v).uf3 364799000)+
   Z₀.card*Fintype.card (TriangleT 10500 364799000)+
   ucL D t*Fintype.card (TriangleT 20000 364799000):=by
 rw[ug2.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.us576W f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.dH7476W x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.us576W f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=10500:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.us576W f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.dH7476W x_1.val).mass60 x_2.val) 364799000))=
   ∑v∈places M,(b.dH7476W v).uf3 364799000:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.dH7476W v).uf3 364799000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.dH7476W i.val).mass60 k) 364799000))
 rw[hL]
include w
theorem uDJ876W (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.dH7476W v).uf3 364799000))+
  (3*(364799000+1)*109736137500000+2500000*12449*12450*12451)*(regular D).card+
  (3*(364799000+1)*158647875000000+2500000*18349*18350*18351)*D.n3+
  65757118046637787500000*(ugf D t).card ≤
  3*(364799000+1)*100050*b.funds M:=by
 let Creg:=3*(364799000+1)*109736137500000+2500000*12449*12450*12451
 let C3:=3*(364799000+1)*158647875000000+2500000*18349*18350*18351
 let C1:ℕ:=65757118046637787500000
 let R1:=(ugf D t).image (fun i=>some (x i))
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
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 have valR1:C1*(ugf D t).card=∑v∈places M,if v∈R1 then C1 else 0:=by
  have eqR1:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR1,Finset.sum_const,eqR1,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.dH7476W v).uf3 364799000))+Creg*(regular D).card+C3*D.n3+C1*(ugf D t).card≤_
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
  exact (b.d _).uDPv76W D hi1 hk hw
 rw[if_neg live,Nat.add_zero]
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d (some (x i))).uDP376W D (some (x i)) mi mw ((b.d (some (x i))).uAVS76W (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by clear * - hk3; omega))).1 hk3
   exact (b.d (some (x i))).uDQB76W D (some (x i)) mi mw ((b.d (some (x i))).uAVS76W (D:=D) (i:=i) (.inr hk3) mw (by decide))
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).allH7476W D v
theorem uC9J76W (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:RangeH7476W (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=uAAW76W (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.billT B.T (b.us576W f h u₀ u₁ M)+
  Fintype.card (TriangleW 2000 (B.W+364799000*r.natDegree+17653*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply uCC976W a (sumsR D)
 dsimp only[uAAW76W]
 rw[b.uBVY76W,zn]
 have sv:=b.uDJ876W w cl kcap
 have htn:=uk8 10500 364799000 (by decide)
 have htj:=uk8 20000 364799000 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 10500 364799000))+D.n0*((10500-1)*10500*(10500+1))=D.n0*(3*10500*(10500+1)*(364799000+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 10500 364799000))+D.n0*((10500-1)*10500*(10500+1))
      = D.n0*(6*Fintype.card (TriangleT 10500 364799000)+(10500-1)*10500*(10500+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 364799000))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(364799000+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 364799000))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 364799000)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 have card:(ugf D t).card=D.n1-ucL D t:=by have hc:=uv0 D t;clear * - hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem uCO576W
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.us576W f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 12450:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS76W (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us576W,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,dH7476W,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOx76W
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us576W f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 18350:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).uAVS76W (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us576W,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,dH7476W,mass,(m i hi).1,(m i hi).2]
 rfl
theorem uCOp76W
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,6450≤k∧∃j,b.us576W f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.dH7476W (some (x i))).mass60 [y D i],by rw[dH7476W,uc7.uA8t76W _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us576W,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOh76W (i:I) (hi:i∈Z₀):
 ∃j,b.us576W f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 10500:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCPD76W (i:I) (hi:i∈J60 D t):
 ∃j,b.us576W f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g76W (M:Finset L) (i:K):ℕ:=∑v∈places M,(b.dH7476W v).credit i
theorem uDHs76W (a:udI D U P S r t u g ix loss)
 (lowG:∀j∈Z₀,D.k j=0) {i:K} (hi:i∈U) :
 b.reward M i ≤ b.u8g76W M i + 8250*good D P S t i Z₀:=by
 let A:=(uff D (P i) (S i*t) t)\Z₀
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈places M,(if v∈V then 8250 else 0)≤8250*good D P S t i Z₀:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold reward u8g76W
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have paid (k:List L) (h:uc7.uACR76W D v k) (sc:d.scored i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=lowG _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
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
  ·have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).scored i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.mark13 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.uACR76W D v k ∧ d.scored i k
 have count:Uv.card≤1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[x_inj (Option.some.inj (hu.symm.trans hl))]
 have lim:8250*Uv.card≤(if v∈V then 8250 else 0):=by
  split
  ·omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (paid k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 8250,←smul_eq_mul,←Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.scored i k then d.d.wt k else 0)≤
  (∑k∈d.d.keys,if d.scored i k then uc7.u0l76W d D v k else 0)+_
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0l76W
 by_cases sc:d.scored i k <;> by_cases goal:uc7.uACR76W D v k <;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false] <;>
   (try split) <;> omega
def u5k76W (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.dH7476W none).ugd i
 | some v=>(b.dH7476W (some v)).ugd i+ukJ T 10500 v+ukJ (J60 D t) 20000 v
theorem uCTO76W (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5k76W T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.dH7476W (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k76W,uc7.ugd,uc7.pack60,d,ukJ,no] at h
theorem uBTF76W (M:Finset L)
 (h:RangeH7476W (b.funds M) D.n0 (ucL D t) r.natDegree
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
 have e:=uCHW76W h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
include w in
theorem uBjI76W (T:Finset I) (i:K):
 b.u8g76W M i+5*(10500*T.card+20000*ucL D t)≤
  5*(b.u5k76W T i none+∑v∈M,b.u5k76W T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.dH7476W v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.dH7476W v).ugd i)] at z
 change b.u8g76W M i≤_ at z
 simp only[u5k76W,Finset.sum_add_distrib,u47 _ w.grid]
 change _≤5*((b.dH7476W none).ugd i+
   ((∑v∈M,(b.dH7476W (some v)).ugd i)+10500*T.card+20000*ucL D t))
 omega
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev boxH7476W (M:Finset L):=uAAW76W (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem uBAg76W
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 (check:Meets (b.us576W f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5k76W T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.dH7476W v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.dH7476W v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k76W,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=x_inj he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.uBP276W _ D (some (x m)) (p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.dH7476W (some (x m))).ugd i=0:=by
    apply uc7.uBP276W
    rw[dry]
    exact uc7.blank.zero_value (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhP76W (N:Motion L (b.boxH7476W M)) (m:N.m=2000)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.boxH7476W M)→ L}
 (check:Meets (b.us576W f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.boxH7476W M).W<b.u8g76W M i+5*(10500*T.card+20000*ucL D t+2000*G.natDegree)):
 sectionValue c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5k76W T i)
  (fun x hx e=>ex x (b.uCTO76W T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAg76W f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAg76W f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjI76W w T i
 rw[m]
 omega
end
section
def uARL76W (M:Finset L):Prop:=
 RangeH7476W (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uDGf76W (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:AccountH7476W D r t u ix) (lowG:∀j∈Z₀,D.k j=0) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1476820≤good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2241+l+ucL D t) k 515):
 b.uARL76W M∧5*(b.boxH7476W M).W<b.u8g76W M i+5*(10500*l+20000*ucL D t+2000*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine uBls76W (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.uAp3 a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 have sw:=b.uDHs76W (M:=M) a lowG hi
 clear * - er ok sw
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def capH7476W (q:ℕ):CapWitness:=
 ⟨true,1147,9828572482,140,113,428132,11776476672,(if q=1 then 21602952002 else 37318755251),0,0⟩
theorem uBkc76W {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+1950*z0.card+6000*z1.card≤12450*1476820+300036000)
 (k0:∀i∈z0,10500≤v i) (k1:∀i∈z1,6450≤v i) (k2:∀i:I,i∉z0→i∉z1→12450≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6225:ℤ)*((T.card:ℤ)-1476820)≤300036000:=by
 have lb (i:I):12450≤v i+(if i∈z0 then 1950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 1950 else 0)≤1950*z0.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 1950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)≤6000*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem payH7476W {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.uARL76W M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤17653)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*364799000)
 (wt:ubm Q wY≤(b.boxH7476W M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10500≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,6450≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉ugf D t→12450≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:ubm Q wY≤21500000000:=wt.trans (uBYN76W ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+1950*z0.card+6000*(ugf D t).card≤12450*1476820+300036000:=by
  rw[z0c]
  change ubm Q wY≤uug76W _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4579999999900000000*q):=
  SliceTicket.lineOrder Q 6225 17653 (q*364799000) 21500000000 300036000
   (capH7476W q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkc76W (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
