import ProximityPrize.SubmissionBinaryLower.Line60
local notation "OB" a:arg => (by clear * - a;omega)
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
def uuf (F n j r reg n3:ℕ):ℕ:=
 (6172165259*1000000000000+1233005*F+3329636090000000*n+
  13438140850000000*j+239911910000000*r-
  989046380000000*reg-1962754830000000*n3)/1000000000000
def F9c (F n j r reg n3:ℕ):Box:=⟨1048575,uuf F n j r reg n3,16228,381586166,by decide⟩
structure FE7 (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 DP2:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 Bjw:j<=n1
 BNZ:uuf F n j r reg n3+2950*n+6000*(n1-j)<=11430*1476660+287743200
theorem Rlp {F n j r k reg n3 n1:ℕ} (h:FE7 F n j r k reg n3 n1):uuf F n j r reg n3<=21500000000:=by
 have:=h.BNZ
 omega
private theorem K2 (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=uuf F n j r reg n3
 1000000000000*L+989046380000000*reg+1962754830000000*n3<=
   6172165259*1000000000000+1233005*F+3329636090000000*n+
   13438140850000000*j+239911910000000*r/\
 6172165259*1000000000000+1233005*F+3329636090000000*n+
   13438140850000000*j+239911910000000*r<
   1000000000000*(L+1)+989046380000000*reg+1962754830000000*n3:=by
 dsimp only
 set S:=6172165259*1000000000000+1233005*F+3329636090000000*n+
   13438140850000000*j+239911910000000*r
 have hs:989046380000000*reg+1962754830000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-989046380000000*reg-1962754830000000*n3+989046380000000*reg+1962754830000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-989046380000000*reg-1962754830000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-989046380000000*reg-1962754830000000*n3) (b:=1000000000000) (by decide)
 unfold uuf
 constructor<;>linarith only[eq,hd1,hd2]
theorem SGj {F n j r k reg n3 n1:ℕ} (h:FE7 F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.BNZ
 have many:=h.many
 have lo:=(K2 F n j r reg n3 many).2
 omega
theorem SCo {F n j r k reg n3 n1 A:ℕ} (h:FE7 F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    103465032978603862500000*(n1-j)+
    (3*(381586166+1)*170632687500000+2500000*11429*11430*11431)*reg+
    (3*(381586166+1)*249634425000000+2500000*17329*17330*17331)*n3<=
    3*(381586166+1)*100050*F+
    2500000*((3*(381586166+1)*8480*8481-8479*8480*8481)*n+
             (3*(381586166+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (BQh 2790 (uuf F n j r reg n3+381586166*r+16228*k) 1048575)<
 Fintype.card (Col (F9c F n j r reg n3)):=by
 have c:=CxO (F9c F n j r reg n3)
 simp only[F9c] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=K2 F n j r reg n3 h56
 have Abb:1048575*2790<=uuf F n j r reg n3+381586166*r+16228*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2790 (uuf F n j r reg n3+381586166*r+16228*k) 1048575 Abb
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
variable {D:Mt}
open ube ubQ ubQ.ub2 ubQ.ub2.Wz
attribute [local irreducible] LY
open ubQ.ub2.ugW (A19 ALf BPA)
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix XC:ℕ}
variable {i:ℕ}
section
open ug2
section
theorem Rtw {w n m v db dt du ix back j l g reg a h q F E Ov:ℕ}
 (ps:Jii ((w:ℤ)-5242874) n m v db dt du ix back j l g Ov)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+220*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:50*q+Ov<=50*dt)
 (A9H:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (BXI:10000*(w-1048574+4*(a+dt+ix))+27150*1476660+9500*v<=
    E+10000*(4*db+du+4*dt+q+h)+27150*(l+j)) (degree:db<=g+a):
 FE7 F n j db (db+dt+ix) reg v m/\
 5*uuf F n j db reg v<E+5*(8480*l+20000*j+2790*g):=by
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
 have BiW:(1000000000000:ℤ)*(uuf F n j db reg v:ℤ)+989046380000000*reg+1962754830000000*v<=
   6172165259*1000000000000+1233005*F+3329636090000000*n+
   13438140850000000*j+239911910000000*db:=by exact_mod_cast hlo
 have BiY:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,OB sm,OB sm,h56,jm,?_⟩,?_⟩
 .have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=OB jm
  have hq0:(0:ℤ)<=q:=by positivity
  have Tj:(0:ℤ)<=h:=by positivity
  have:(uuf F n j db reg v:ℤ)+2950*n+6000*((m-j:ℕ):ℤ)<=11430*1476660+287743200:=by
   linarith only[p2,BSh,hbk,BiW,BiY,hmZ,hq0,Tj,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 .have CMg:10000*((w:ℤ)-1048574+4*(a+dt+ix))+27150*1476660+9500*v<=
     E+10000*(4*db+du+4*dt+q+h)+27150*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=OB wf
   have h1:=Int.ofNat_le.mpr BXI
   push_cast at h1
   linarith only[h1,h0]
  have B6j:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have COi:50*(q:ℤ)+Ov<=50*dt:=by exact_mod_cast gg
  have CMf:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uuf F n j db reg v:ℤ)<E+5*(8480*l+20000*j+2790*g):=by
   linarith only[p1,BSh,hbk,BiW,BiY,CMg,B6j,COi,CMf,Int.natCast_nonneg Ov]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def GAs (D:Mt) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\ k=[y D i]/\ (D.k i=2 \/D.k i=3 \/D.k i=1)
def u0k (a:uc7) (D:Mt) (v:Option L) (k:List L):ℕ:=
 if GAs D v k/\ 23350<=a.d.wt k then a.d.wt k-13350 else a.d.wt k
def urB (a:uc7) (D:Mt) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0k a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0k
    split<;>omega⟩,a.AMp,a.word⟩
variable (a:uc7)
theorem MrM (D:Mt) (v:Option L) (k:List L):
 (a.urB D v).d.wt k<=a.d.wt k:=by
 change u0k a D v k<=a.d.wt k
 unfold u0k
 split<;>omega
theorem SPN (D:Mt) (v:Option L) (k:List L):
 (a.urB D v).AK1 k<=a.AK1 k:=by
 have h:=a.MrM D v k
 unfold AK1 scale
 omega
theorem M6F (D:Mt) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.urB D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.Bus i) fun k _=>a.SPN D v k
theorem ICe {i:I} (hi:D.k i=2 \/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:23350<=t):
 (a.urB D (some (x i))).AK1 [y D i]=scale (t-13350):=by
 have h:GAs D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0k a D (some (x i)) [y D i])=_
 rw[u0k,hw,ite_eq_left ⟨h,ht⟩]
theorem MrY {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.urB D (some (x i))).AK1 [y D i]=scale (a.d.wt [y D i]-13350):=by
 have h:GAs D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0k a D (some (x i)) [y D i])=_
 rw[u0k,ite_eq_left ⟨h,by omega⟩]
theorem HaW (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (AN2 ((a.urB D v).AK1 k) 381586166))<=3*(381586166+1)*100050*(a.d.wt k)^2:=by
 exact ((a.urB D v).DEB 381586166 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.MrM D v k) _))
theorem OyB (D:Mt) (v:Option L):
 2500000*(6*(a.urB D v).uf3 381586166)<=3*(381586166+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.HaW D v hj
theorem SmJ (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.urB D v).AK1 k=11430):
 2500000*(6*(a.urB D v).uf3 381586166)+
  (3*(381586166+1)*170632687500000+2500000*11429*11430*11431)<=
  3*(381586166+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.urB D v).AK1 j) 381586166)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.HaW D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have A5C:=uk8 11430 381586166 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem Smn (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.urB D v).AK1 k=17330):
 2500000*(6*(a.urB D v).uf3 381586166)+
  (3*(381586166+1)*249634425000000+2500000*17329*17330*17331)<=
  3*(381586166+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.urB D v).AK1 j) 381586166)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.HaW D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have A5C:=uk8 17330 381586166 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem SmX (D:Mt) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.urB D (some (x i))).uf3 381586166)+103465032978603862500000<=
  3*(381586166+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (AN2 ((a.urB D v).AK1 k) 381586166))+103465032978603862500000<=
      3*(381586166+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (AN2 ((a.urB D (some (x i))).AK1 [y D i]) 381586166))+_<=_
  rw[a.MrY hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-13350)=b-2670:=by change scale (a.d.wt k-13350)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  .rw[heq]
   have ht:=uk8 5430 381586166 (by decide)
   rw[show (8100:ℕ)-2670=5430 by decide]
   linarith only[ht]
  .obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2670=5431+q by omega]
   have h1:=EOe (5431+q) 381586166
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.urB D v).AK1 j) 381586166)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.HaW D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.AOj
variable {M:Finset L} {ABn:Finset I} (b:AOj U D P S r t u g ix ABn)
variable (w:CMA M U D P S r t u g)
section
abbrev CIH (v:Option L):uc7:=(b.d v).urB D v
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
def us4 (M:Finset L):b.Dnm M->Center L:=
 Sum.elim (fun z=>(b.CIH z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 8480)
   (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 20000))
theorem Rjb (M:Finset L):
 ug2.BF4 381586166 (b.us4 f h Kc Kl M)=
   (∑v∈AB9 M,(b.CIH v).uf3 381586166)+
   ABn.card*Fintype.card (AN2 8480 381586166)+
   YX D t*Fintype.card (AN2 20000 381586166):=by
 rw[ug2.BF4,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:AB9 M) (y:(b.d x.val).d.keys),(b.us4 f h Kc Kl M (Sum.inl ⟨x,y⟩)).m=(b.CIH x.val).AK1 y.val:=fun _ _=>rfl
 have h2:∀(a:ABn),(b.us4 f h Kc Kl M (Sum.inr (Sum.inl a))).m=8480:=fun _=>rfl
 have h3:∀(a:vA D t),(b.us4 f h Kc Kl M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(vA D t).card=YX D t:=rfl
 rw[hJ]
 have hL:(∑x_1:AB9 M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (AN2 ((b.CIH x_1.val).AK1 x_2.val) 381586166))=
   ∑v∈AB9 M,(b.CIH v).uf3 381586166:=by
  rw[<-Finset.sum_coe_sort (AB9 M) (fun v=>(b.CIH v).uf3 381586166)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (AN2 ((b.CIH i.val).AK1 k) 381586166))
 rw[hL]
include w
theorem SkE (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3):
 2500000*(6*(∑v∈AB9 M,(b.CIH v).uf3 381586166))+
  (3*(381586166+1)*170632687500000+2500000*11429*11430*11431)*(regular D).card+
  (3*(381586166+1)*249634425000000+2500000*17329*17330*17331)*D.n3+
  103465032978603862500000*(ugf D t).card<=
  3*(381586166+1)*100050*b.AUJ M:=by
 let BMP:=3*(381586166+1)*170632687500000+2500000*11429*11430*11431
 let C3:=3*(381586166+1)*249634425000000+2500000*17329*17330*17331
 let C1:ℕ:=103465032978603862500000
 let R1:=(ugf D t).image (fun i=>some (x i))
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
 have Cyn:R1⊆AB9 M:=by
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
 have Cys:C1*(ugf D t).card=∑v∈AB9 M,if v∈R1 then C1 else 0:=by
  have C1C:R1.card=(ugf D t).card:=Finset.card_image_of_injective _ (fun _ _ g=>AaR (Option.some.inj g))
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr Cyn,Finset.sum_const,C1C,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈AB9 M,(b.CIH v).uf3 381586166))+BMP*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
 rw[AUJ,CPS,CMw,Cys,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases AMp:v∈R1
 .obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp AMp
  obtain ⟨hi1,ht⟩:=(Finset.mem_filter.mp hi).2
  have nv:some (x i)∉R:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=AaR (Option.some.inj he)
   subst j
   have UA:=(Finset.mem_filter.mp hj).2
   clear * - hi1 UA
   omega
  have n3:some (x i)∉R3:=by
   intro hh
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hh
   have eq:=AaR (Option.some.inj he)
   subst j
   have UA:=(Finset.mem_filter.mp hj).2
   clear * - hi1 UA
   omega
  have yes:some (x i)∈R1:=Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp only[nv,n3,yes,ite_true,ite_false,Nat.add_zero]
  obtain ⟨hk,hw,_⟩:=(b.A00 i ht).2 hi1
  exact (b.d _).SmX D hi1 hk hw
 rw[if_neg AMp,Nat.add_zero]
 by_cases hR:v∈R
 .have h3:v∉R3:=Finset.disjoint_left.mp AYr hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.Ya i hi
  exact (b.d (some (x i))).SmJ D (some (x i)) mi mw ((b.d (some (x i))).ICe (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 .by_cases h3:v∈R3
  .simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.A00 i (cl i (OB hk3))).1 hk3
   exact (b.d (some (x i))).Smn D (some (x i)) mi mw ((b.d (some (x i))).ICe (D:=D) (i:=i) (.inr hk3) mw (by decide))
  .simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).OyB D v
theorem SAa (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3) (zn:ABn.card=D.n0)
 (a:FE7 (b.AUJ M) D.n0 (YX D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=F9c (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
 ug2.BF4 B.T (b.us4 f h Kc Kl M)+
  Fintype.card (BQh 2790 (B.W+381586166*r.natDegree+16228*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply SCo a (ByU D)
 dsimp only[F9c]
 rw[b.Rjb,zn]
 have sv:=b.SkE w cl US
 have htn:=uk8 8480 381586166 (by decide)
 have htj:=uk8 20000 381586166 (by decide)
 have hn:6*(D.n0*Fintype.card (AN2 8480 381586166))+D.n0*((8480-1)*8480*(8480+1))=D.n0*(3*8480*(8480+1)*(381586166+1)):=by
  calc 6*(D.n0*Fintype.card (AN2 8480 381586166))+D.n0*((8480-1)*8480*(8480+1))
      =D.n0*(6*Fintype.card (AN2 8480 381586166)+(8480-1)*8480*(8480+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(YX D t*Fintype.card (AN2 20000 381586166))+YX D t*((20000-1)*20000*(20000+1))=YX D t*(3*20000*(20000+1)*(381586166+1)):=by
  calc 6*(YX D t*Fintype.card (AN2 20000 381586166))+YX D t*((20000-1)*20000*(20000+1))
      =YX D t*(6*Fintype.card (AN2 20000 381586166)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-YX D t:=by have hc:=uv0 D t;clear * - hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem SLg
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈regular D):∃j,b.us4 f h Kc Kl M j=
 Apu (x i) (ι (Kc i)) (ι (Kl i)) 11430:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.Ya i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).ICe (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us4,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,CIH,mass,(m i hi).1,(m i hi).2]
 rfl
theorem SMT
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us4 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 17330:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.A00 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).ICe (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us4,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,CIH,mass,(m i hi).1,(m i hi).2]
 rfl
theorem SML
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,5430<=k/\∃j,b.us4 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) k:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.A00 i ht).2 h1
 refine ⟨(b.CIH (some (x i))).AK1 [y D i],by rw[CIH,uc7.MrY _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us4,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem SMD (i:I) (hi:i∈ABn):
 ∃j,b.us4 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 8480:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem SMZ (i:I) (hi:i∈vA D t):
 ∃j,b.us4 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8f (M:Finset L) (i:K):ℕ:=∑v∈AB9 M,(b.CIH v).AFp i
theorem Sjo (a:udI D U P S r t u g ix XC)
 (A15:∀j∈ABn,D.k j=0) {i:K} (hi:i∈U):
 b.APv M i<=b.u8f M i+13350*good D P S t i ABn:=by
 let A:=(uff D (P i) (S i*t) t)\ABn
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈AB9 M,(if v∈V then 13350 else 0)<=13350*good D P S t i ABn:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold APv u8f
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have RA (k:List L) (h:uc7.GAs D v k) (sc:d.Agw i k):v∈V:=by
  obtain ⟨j,rfl,rfl,hh⟩:=h
  refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨?_,fun h0=>by have:=A15 _ h0;omega⟩,rfl⟩
  rcases hh with two|three|one
  .have inR:j∈regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
   obtain ⟨_,wt,bd⟩:=b.Ya j inR
   have p:=bd i hi
   change (b.d (some (x j))).Agw i [y D j] at sc
   rw[uc7.value,wt,ite_eq_left sc] at p
   by_contra nh
   have h0:Bfe D P S t i ABn j=0:=ite_eq_right (fun ht=>nh (Finset.mem_sdiff.mp ht).1)
   rw[h0] at p
   norm_num at p
  .exact ((b.A00 j (a.clear j (by omega))).1 three).2.2 i hi sc
  .have tn:t.eval (BinaryIRSProfile.domain j)≠0:=by
    intro eq
    change (b.d (some (x j))).Agw i [y D j] at sc
    rw[b.dry j eq] at sc
    exact sc.1
   exact ((b.A00 j tn).2 one).2.2 i hi sc
 let Uv:=d.d.keys.filter fun k=>uc7.GAs D v k/\ d.Agw i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[AaR (Option.some.inj (hu.symm.trans hl))]
 have lim:13350*Uv.card<=(if v∈V then 13350 else 0):=by
  split
  .omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (RA k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 13350,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.Agw i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.Agw i k then uc7.u0k d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0k
 by_cases sc:d.Agw i k<;>by_cases goal:uc7.GAs D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5j (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.CIH none).ugd i
 | some v=>(b.CIH (some v)).ugd i+ukJ T 8480 v+ukJ (vA D t) 20000 v
theorem SOl (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5j T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.CIH (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5j,uc7.ugd,uc7.Bus,d,ukJ,no] at h
theorem Rhy (M:Finset L)
 (h:FE7 (b.AUJ M) D.n0 (YX D t) r.natDegree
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
 have e:=SGj h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ AaR,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem Rr9 (T:Finset I) (i:K):
 b.u8f M i+5*(8480*T.card+20000*YX D t)<=
  5*(b.u5j T i none+∑v∈M,b.u5j T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=AB9 M) fun v _=>(b.CIH v).DnD i)
 rw[<-Finset.mul_sum,B06 M (fun v=>(b.CIH v).ugd i)] at z
 change b.u8f M i<=_ at z
 simp only[u5j,Finset.sum_add_distrib,u47 _ w.oD]
 change _<=5*((b.CIH none).ugd i+
   ((∑v∈M,(b.CIH (some v)).ugd i)+8480*T.card+20000*YX D t))
 omega
end
section
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
abbrev Dat (M:Finset L):=F9c (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B->L}
theorem M14
 (p:b.CCu f h Kc Kl M i z A T)
 (check:BG6 (b.us4 f h Kc Kl M) c)
 (v:Option L) (hv:v∈AB9 M):
 (X:L[X])^(b.u5j T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.CIH v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.CIH v).Dah v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5j,ukJ,ukJ]
  split_ifs with ht hj hj
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=AaR he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.AhT _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.M6F _ D (some (x m)) (p.AhT _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.CIH (some (x m))).ugd i=0:=by
    apply uc7.M6F
    rw[dry]
    exact uc7.blank.DZY (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.AMp i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  .simpa using step
include w in
theorem S1k (N:B49 L (b.Dat M)) (m:N.m=2790)
 (p:b.CCu f h Kc Kl M i z A T)
 {c:Col (b.Dat M)->L}
 (check:BG6 (b.us4 f h Kc Kl M) c) (ok:Acf c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (MG:G∣N.MG z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (O1:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.Dat M).W<b.u8f M i+5*(8480*T.card+20000*YX D t+2790*G.natDegree)):
 BfJ c z A=0:=by
 refine Adi N c ok z A G pd MG cu cv O1 M (b.u5j T i)
  (fun x hx e=>ex x (b.SOl T i x hx e)) ?_ ?_ ?_
 .intro x hx
  exact b.M14 f h Kc Kl p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 .exact b.M14 f h Kc Kl p check none (Finset.mem_insert_self _ _)
 have:=b.Rr9 w T i
 rw[m]
 omega
end
section
def H97 (M:Finset L):Prop:=
 FE7 (b.AUJ M) D.n0 (YX D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem Si1 (a:udI D U P S r t u g ix XC) (ct:AYY D)
 (KX:Fk1 D r t u ix) (A15:∀j∈ABn,D.k j=0) (eq:ABn.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476660<=good D P S t i ABn+l+YX D t)
 (no:¬uij D r t u ix (2401+l+YX D t) k 515):
 b.H97 M/\5*(b.Dat M).W<b.u8f M i+5*(8480*l+20000*YX D t+2790*k):=by
 have ps:=KX.work a.tn _ _ lk kg no
 have A9H:=b.DE6 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at A9H
 have wf:5242874<=D.Mg:=by
  have h:=D.ARc
  norm_num[wY] at h
  omega
 refine Rtw (a:=(S i).natDegree) ps wf (ByU D) KX.AoU.1 KX.AoU.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.GBq a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact A9H) ?_ deg
 rw[B47,cover] at er
 unfold N47.H at er
 have sw:=b.Sjo (M:=M) a A15 hi
 clear * - er ok sw
 omega
end
section
open udo (AQc)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (Tg)
def OyZ (q:ℕ):AQc:=
 ⟨true,1042,10268657817,134,122,427963,11299211607,(if q=1 then 21565772272 else 37483028324),0,0⟩
theorem Rs8 {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (AYr:Disjoint z0 z1)
 (h:W+2950*z0.card+6000*z1.card<=11430*1476660+287743200)
 (k0:∀i∈z0,8480<=v i) (k1:∀i∈z1,5430<=v i) (k2:∀i:I,i∉z0→i∉z1->11430<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5715:ℤ)*((T.card:ℤ)-1476660)<=287743200:=by
 have lb (i:I):11430<=v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  .have h1:i∉z1:=Finset.disjoint_left.mp AYr h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  .by_cases h1:i∈z1
   .simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   .simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have ACa:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at ACa
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)<=2950*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem O2z {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (ok:b.H97 M) (z0:Finset I) (z0c:z0.card=D.n0) (AYr:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=16228)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*381586166)
 (wt:Vi Q wY<=(b.Dat M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,8480<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k1:∀i∈ugf D t,5430<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k2:∀i:I,i∉z0→i∉ugf D t->11430<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 have sz:Vi Q wY<=21500000000:=wt.trans (Rlp ok)
 have Ag7:=ok.BNZ
 have h1c:=uv0 D t
 have hd:Vi Q wY+2950*z0.card+6000*(ugf D t).card<=11430*1476660+287743200:=by
  rw[z0c]
  change Vi Q wY<=uuf _ _ _ _ _ _ at wt
  clear * - wt Ag7 h1c
  omega
 have AOE:AaN Kc Kl q E P Az (4579999999900000000*q):=
  AaN.lineOrder Q 5715 16228 (q*381586166) 21500000000 287743200
   (OyZ q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>Rs8 (fun i=>YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
    AYr hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>AOE,?_⟩
 .intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
