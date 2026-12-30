import ProximityPrize.SubmissionBinaryLower.Line60
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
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
def F9d (F n j r reg n3:ℕ):Box:=⟨1048575,uug F n j r reg n3,16480,380000000,by decide⟩
structure FE8 (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 DP2:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 Bjw:j<=n1
 BNZ:uug F n j r reg n3+1508*n+6000*(n1-j)<=11608*1476660+287785920
theorem Rlq {F n j r k reg n3 n1:ℕ} (h:FE8 F n j r k reg n3 n1):uug F n j r reg n3<=21500000000:=by
 have:=h.BNZ
 omega
private theorem K6 (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=uug F n j r reg n3
 1000000000000*L+909121730000000*reg+1804221350000000*n3<=
   6465014764*1000000000000+1214152*F+4132329750000000*n+
   13173051870000000*j+43724030000000*r/\
 6465014764*1000000000000+1214152*F+4132329750000000*n+
   13173051870000000*j+43724030000000*r<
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
theorem SGk {F n j r k reg n3 n1:ℕ} (h:FE8 F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.BNZ
 have many:=h.many
 have lo:=(K6 F n j r reg n3 many).2
 omega
theorem SCp {F n j r k reg n3 n1 A:ℕ} (h:FE8 F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    97434910230681757500000*(n1-j)+
    (3*(380000000+1)*160380332500000+2500000*11607*11608*11609)*reg+
    (3*(380000000+1)*234131070000000+2500000*17507*17508*17509)*n3<=
    3*(380000000+1)*100050*F+
    2500000*((3*(380000000+1)*10100*10101-10099*10100*10101)*n+
             (3*(380000000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (BQh 1200 (uug F n j r reg n3+380000000*r+16480*k) 1048575)<
 Fintype.card (Col (F9d F n j r reg n3)):=by
 have c:=CxO (F9d F n j r reg n3)
 simp only[F9d] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=K6 F n j r reg n3 h56
 have Abb:1048575*1200<=uug F n j r reg n3+380000000*r+16480*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 1200 (uug F n j r reg n3+380000000*r+16480*k) 1048575 Abb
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
theorem Rtx {w n m v db dt du ix back j l g reg a h q F E Ov:ℕ}
 (ps:Jij ((w:ℤ)-5242874) n m v db dt du ix back j l g Ov)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+220*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:50*q+Ov<=50*dt)
 (A9H:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (BXI:10000*(w-1048574+4*(a+dt+ix))+28040*1476660+9500*v<=
    E+10000*(4*db+du+4*dt+q+h)+28040*(l+j)) (degree:db<=g+a):
 FE8 F n j db (db+dt+ix) reg v m/\
 5*uug F n j db reg v<E+5*(10100*l+20000*j+1200*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=OB shape
 obtain ⟨hlo,_⟩:=K6 F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=OD back du dt
 have BSh:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=OB wf
  have h1:=Int.ofNat_le.mpr A9H
  push_cast at h1
  linarith only[h1,h0]
 have BiW:(1000000000000:ℤ)*(uug F n j db reg v:ℤ)+909121730000000*reg+1804221350000000*v<=
   6465014764*1000000000000+1214152*F+4132329750000000*n+
   13173051870000000*j+43724030000000*db:=by exact_mod_cast hlo
 have BiY:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,OC sm jt,OB sm,OB sm,h56,jm,?_⟩,?_⟩
 .have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=OB jm
  have hq0:(0:ℤ)<=q:=by positivity
  have Tj:(0:ℤ)<=h:=by positivity
  have:(uug F n j db reg v:ℤ)+1508*n+6000*((m-j:ℕ):ℤ)<=11608*1476660+287785920:=by
   linarith only[p2,BSh,hbk,BiW,BiY,hmZ,hq0,Tj,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 .have CMg:10000*((w:ℤ)-1048574+4*(a+dt+ix))+28040*1476660+9500*v<=
     E+10000*(4*db+du+4*dt+q+h)+28040*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=OB wf
   have h1:=Int.ofNat_le.mpr BXI
   push_cast at h1
   linarith only[h1,h0]
  have B6j:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have COi:50*(q:ℤ)+Ov<=50*dt:=by exact_mod_cast gg
  have CMf:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(uug F n j db reg v:ℤ)<E+5*(10100*l+20000*j+1200*g):=by
   linarith only[p1,BSh,hbk,BiW,BiY,CMg,B6j,COi,CMf,Int.natCast_nonneg Ov]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def GAt (D:Mt) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\ k=[y D i]/\ (D.k i=2 \/D.k i=3 \/D.k i=1)
def u0l (a:uc7) (D:Mt) (v:Option L) (k:List L):ℕ:=
 if GAt D v k/\ 22460<=a.d.wt k then a.d.wt k-12460 else a.d.wt k
def urC (a:uc7) (D:Mt) (v:Option L):uc7:=
 ⟨⟨a.d.keys,u0l a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold u0l
    split<;>omega⟩,a.AMp,a.word⟩
variable (a:uc7)
theorem MrN (D:Mt) (v:Option L) (k:List L):
 (a.urC D v).d.wt k<=a.d.wt k:=by
 change u0l a D v k<=a.d.wt k
 unfold u0l
 split<;>omega
theorem SPO (D:Mt) (v:Option L) (k:List L):
 (a.urC D v).AK1 k<=a.AK1 k:=by
 have h:=a.MrN D v k
 unfold AK1 scale
 omega
theorem M6G (D:Mt) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.urC D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.Bus i) fun k _=>a.SPO D v k
theorem ICf {i:I} (hi:D.k i=2 \/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:22460<=t):
 (a.urC D (some (x i))).AK1 [y D i]=scale (t-12460):=by
 have h:GAt D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (u0l a D (some (x i)) [y D i])=_
 rw[u0l,hw,ite_eq_left ⟨h,ht⟩]
theorem MrZ {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.urC D (some (x i))).AK1 [y D i]=scale (a.d.wt [y D i]-12460):=by
 have h:GAt D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (u0l a D (some (x i)) [y D i])=_
 rw[u0l,ite_eq_left ⟨h,by omega⟩]
theorem HaX (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (AN2 ((a.urC D v).AK1 k) 380000000))<=3*(380000000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.urC D v).DEB 380000000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.MrN D v k) _))
theorem OyC (D:Mt) (v:Option L):
 2500000*(6*(a.urC D v).uf3 380000000)<=3*(380000000+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.HaX D v hj
theorem SmK (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.urC D v).AK1 k=11608):
 2500000*(6*(a.urC D v).uf3 380000000)+
  (3*(380000000+1)*160380332500000+2500000*11607*11608*11609)<=
  3*(380000000+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.urC D v).AK1 j) 380000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.HaX D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have A5C:=uk8 11608 380000000 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem Smo (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.urC D v).AK1 k=17508):
 2500000*(6*(a.urC D v).uf3 380000000)+
  (3*(380000000+1)*234131070000000+2500000*17507*17508*17509)<=
  3*(380000000+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.urC D v).AK1 j) 380000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.HaX D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have A5C:=uk8 17508 380000000 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem SmY (D:Mt) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.urC D (some (x i))).uf3 380000000)+97434910230681757500000<=
  3*(380000000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (AN2 ((a.urC D v).AK1 k) 380000000))+97434910230681757500000<=
      3*(380000000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (AN2 ((a.urC D (some (x i))).AK1 [y D i]) 380000000))+_<=_
  rw[a.MrZ hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-12460)=b-2492:=by change scale (a.d.wt k-12460)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  .rw[heq]
   have ht:=uk8 5608 380000000 (by decide)
   rw[show (8100:ℕ)-2492=5608 by decide]
   linarith only[ht]
  .obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2492=5609+q by omega]
   have h1:=EOe (5609+q) 380000000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.urC D v).AK1 j) 380000000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.HaX D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.AOj
variable {M:Finset L} {ABn:Finset I} (b:AOj U D P S r t u g ix ABn)
variable (w:CMA M U D P S r t u g)
section
abbrev CII (v:Option L):uc7:=(b.d v).urC D v
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
def us5 (M:Finset L):b.Dnm M->Center L:=
 Sum.elim (fun z=>(b.CII z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 10100)
   (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 20000))
theorem Rjc (M:Finset L):
 ug2.BF4 380000000 (b.us5 f h Kc Kl M)=
   (∑v∈AB9 M,(b.CII v).uf3 380000000)+
   ABn.card*Fintype.card (AN2 10100 380000000)+
   YX D t*Fintype.card (AN2 20000 380000000):=by
 rw[ug2.BF4,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:AB9 M) (y:(b.d x.val).d.keys),(b.us5 f h Kc Kl M (Sum.inl ⟨x,y⟩)).m=(b.CII x.val).AK1 y.val:=fun _ _=>rfl
 have h2:∀(a:ABn),(b.us5 f h Kc Kl M (Sum.inr (Sum.inl a))).m=10100:=fun _=>rfl
 have h3:∀(a:vA D t),(b.us5 f h Kc Kl M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(vA D t).card=YX D t:=rfl
 rw[hJ]
 have hL:(∑x_1:AB9 M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (AN2 ((b.CII x_1.val).AK1 x_2.val) 380000000))=
   ∑v∈AB9 M,(b.CII v).uf3 380000000:=by
  rw[<-Finset.sum_coe_sort (AB9 M) (fun v=>(b.CII v).uf3 380000000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (AN2 ((b.CII i.val).AK1 k) 380000000))
 rw[hL]
include w
theorem SkF (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3):
 2500000*(6*(∑v∈AB9 M,(b.CII v).uf3 380000000))+
  (3*(380000000+1)*160380332500000+2500000*11607*11608*11609)*(regular D).card+
  (3*(380000000+1)*234131070000000+2500000*17507*17508*17509)*D.n3+
  97434910230681757500000*(ugf D t).card<=
  3*(380000000+1)*100050*b.AUJ M:=by
 let BMP:=3*(380000000+1)*160380332500000+2500000*11607*11608*11609
 let C3:=3*(380000000+1)*234131070000000+2500000*17507*17508*17509
 let C1:ℕ:=97434910230681757500000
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
 change 2500000*(6*(∑v∈AB9 M,(b.CII v).uf3 380000000))+BMP*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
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
  exact (b.d _).SmY D hi1 hk hw
 rw[if_neg AMp,Nat.add_zero]
 by_cases hR:v∈R
 .have h3:v∉R3:=Finset.disjoint_left.mp AYr hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.Ya i hi
  exact (b.d (some (x i))).SmK D (some (x i)) mi mw ((b.d (some (x i))).ICf (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 .by_cases h3:v∈R3
  .simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.A00 i (cl i (OB hk3))).1 hk3
   exact (b.d (some (x i))).Smo D (some (x i)) mi mw ((b.d (some (x i))).ICf (D:=D) (i:=i) (.inr hk3) mw (by decide))
  .simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).OyC D v
theorem SAb (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3) (zn:ABn.card=D.n0)
 (a:FE8 (b.AUJ M) D.n0 (YX D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=F9d (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
 ug2.BF4 B.T (b.us5 f h Kc Kl M)+
  Fintype.card (BQh 1200 (B.W+380000000*r.natDegree+16480*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply SCp a (ByU D)
 dsimp only[F9d]
 rw[b.Rjc,zn]
 have sv:=b.SkF w cl US
 have htn:=uk8 10100 380000000 (by decide)
 have htj:=uk8 20000 380000000 (by decide)
 have hn:6*(D.n0*Fintype.card (AN2 10100 380000000))+D.n0*((10100-1)*10100*(10100+1))=D.n0*(3*10100*(10100+1)*(380000000+1)):=by
  calc 6*(D.n0*Fintype.card (AN2 10100 380000000))+D.n0*((10100-1)*10100*(10100+1))
      =D.n0*(6*Fintype.card (AN2 10100 380000000)+(10100-1)*10100*(10100+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(YX D t*Fintype.card (AN2 20000 380000000))+YX D t*((20000-1)*20000*(20000+1))=YX D t*(3*20000*(20000+1)*(380000000+1)):=by
  calc 6*(YX D t*Fintype.card (AN2 20000 380000000))+YX D t*((20000-1)*20000*(20000+1))
      =YX D t*(6*Fintype.card (AN2 20000 380000000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-YX D t:=by have hc:=uv0 D t;clear * - hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem SLh
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈regular D):∃j,b.us5 f h Kc Kl M j=
 Apu (x i) (ι (Kc i)) (ι (Kl i)) 11608:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.Ya i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).ICf (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us5,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,CII,mass,(m i hi).1,(m i hi).2]
 rfl
theorem SMU
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.us5 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 17508:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.A00 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).ICf (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[us5,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,CII,mass,(m i hi).1,(m i hi).2]
 rfl
theorem SMM
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,5608<=k/\∃j,b.us5 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) k:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.A00 i ht).2 h1
 refine ⟨(b.CII (some (x i))).AK1 [y D i],by rw[CII,uc7.MrZ _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[us5,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem SME (i:I) (hi:i∈ABn):
 ∃j,b.us5 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 10100:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem SMa (i:I) (hi:i∈vA D t):
 ∃j,b.us5 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def u8g (M:Finset L) (i:K):ℕ:=∑v∈AB9 M,(b.CII v).AFp i
theorem Sjp (a:udI D U P S r t u g ix XC)
 (A15:∀j∈ABn,D.k j=0) {i:K} (hi:i∈U):
 b.APv M i<=b.u8g M i+12460*good D P S t i ABn:=by
 let A:=(uff D (P i) (S i*t) t)\ABn
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈AB9 M,(if v∈V then 12460 else 0)<=12460*good D P S t i ABn:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold APv u8g
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have RA (k:List L) (h:uc7.GAt D v k) (sc:d.Agw i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>uc7.GAt D v k/\ d.Agw i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[AaR (Option.some.inj (hu.symm.trans hl))]
 have lim:12460*Uv.card<=(if v∈V then 12460 else 0):=by
  split
  .omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (RA k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 12460,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.Agw i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.Agw i k then uc7.u0l d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.u0l
 by_cases sc:d.Agw i k<;>by_cases goal:uc7.GAt D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def u5k (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.CII none).ugd i
 | some v=>(b.CII (some v)).ugd i+ukJ T 10100 v+ukJ (vA D t) 20000 v
theorem SOm (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5k T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.CII (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5k,uc7.ugd,uc7.Bus,d,ukJ,no] at h
theorem Rhz (M:Finset L)
 (h:FE8 (b.AUJ M) D.n0 (YX D t) r.natDegree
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
 have e:=SGk h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ AaR,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem RsA (T:Finset I) (i:K):
 b.u8g M i+5*(10100*T.card+20000*YX D t)<=
  5*(b.u5k T i none+∑v∈M,b.u5k T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=AB9 M) fun v _=>(b.CII v).DnD i)
 rw[<-Finset.mul_sum,B06 M (fun v=>(b.CII v).ugd i)] at z
 change b.u8g M i<=_ at z
 simp only[u5k,Finset.sum_add_distrib,u47 _ w.oD]
 change _<=5*((b.CII none).ugd i+
   ((∑v∈M,(b.CII (some v)).ugd i)+10100*T.card+20000*YX D t))
 omega
end
section
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
abbrev Dau (M:Finset L):=F9d (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B->L}
theorem M15
 (p:b.CCu f h Kc Kl M i z A T)
 (check:BG6 (b.us5 f h Kc Kl M) c)
 (v:Option L) (hv:v∈AB9 M):
 (X:L[X])^(b.u5k T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.CII v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.CII v).Dah v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5k,ukJ,ukJ]
  split_ifs with ht hj hj
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=AaR he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.AhT _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.M6G _ D (some (x m)) (p.AhT _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.CII (some (x m))).ugd i=0:=by
    apply uc7.M6G
    rw[dry]
    exact uc7.blank.DZY (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.AMp i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  .simpa using step
include w in
theorem S1l (N:B49 L (b.Dau M)) (m:N.m=1200)
 (p:b.CCu f h Kc Kl M i z A T)
 {c:Col (b.Dau M)->L}
 (check:BG6 (b.us5 f h Kc Kl M) c) (ok:Acf c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (MG:G∣N.MG z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (O1:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.Dau M).W<b.u8g M i+5*(10100*T.card+20000*YX D t+1200*G.natDegree)):
 BfJ c z A=0:=by
 refine Adi N c ok z A G pd MG cu cv O1 M (b.u5k T i)
  (fun x hx e=>ex x (b.SOm T i x hx e)) ?_ ?_ ?_
 .intro x hx
  exact b.M15 f h Kc Kl p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 .exact b.M15 f h Kc Kl p check none (Finset.mem_insert_self _ _)
 have:=b.RsA w T i
 rw[m]
 omega
end
section
def H98 (M:Finset L):Prop:=
 FE8 (b.AUJ M) D.n0 (YX D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem Si2 (a:udI D U P S r t u g ix XC) (ct:AYY D)
 (KX:Fk2 D r t u ix) (A15:∀j∈ABn,D.k j=0) (eq:ABn.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476660<=good D P S t i ABn+l+YX D t)
 (no:¬uij D r t u ix (2401+l+YX D t) k 515):
 b.H98 M/\5*(b.Dau M).W<b.u8g M i+5*(10100*l+20000*YX D t+1200*k):=by
 have ps:=KX.work a.tn _ _ lk kg no
 have A9H:=b.DE6 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at A9H
 have wf:5242874<=D.Mg:=by
  have h:=D.ARc
  norm_num[wY] at h
  omega
 refine Rtx (a:=(S i).natDegree) ps wf (ByU D) KX.AoU.1 KX.AoU.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.GBq a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact A9H) ?_ deg
 rw[B47,cover] at er
 unfold N47.H at er
 have sw:=b.Sjp (M:=M) a A15 hi
 clear * - er ok sw
 omega
end
section
open udo (AQc)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (Tg)
def Oya (q:ℕ):AQc:=
 ⟨true,1042,10268657817,134,122,427963,11300886337,(if q=1 then 21567447002 else 37485540420),0,0⟩
theorem Rs9 {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (AYr:Disjoint z0 z1)
 (h:W+1508*z0.card+6000*z1.card<=11608*1476660+287785920)
 (k0:∀i∈z0,10100<=v i) (k1:∀i∈z1,5608<=v i) (k2:∀i:I,i∉z0→i∉z1->11608<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(5804:ℤ)*((T.card:ℤ)-1476660)<=287785920:=by
 have lb (i:I):11608<=v i+(if i∈z0 then 1508 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  .have h1:i∉z1:=Finset.disjoint_left.mp AYr h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  .by_cases h1:i∈z1
   .simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   .simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have ACa:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at ACa
 have c0:(∑i∈T,if i∈z0 then 1508 else 0)<=1508*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 1508 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem O20 {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (ok:b.H98 M) (z0:Finset I) (z0c:z0.card=D.n0) (AYr:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=16480)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*380000000)
 (wt:Vi Q wY<=(b.Dau M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10100<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k1:∀i∈ugf D t,5608<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k2:∀i:I,i∉z0→i∉ugf D t->11608<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 have sz:Vi Q wY<=21500000000:=wt.trans (Rlq ok)
 have Ag7:=ok.BNZ
 have h1c:=uv0 D t
 have hd:Vi Q wY+1508*z0.card+6000*(ugf D t).card<=11608*1476660+287785920:=by
  rw[z0c]
  change Vi Q wY<=uug _ _ _ _ _ _ at wt
  clear * - wt Ag7 h1c
  omega
 have AOE:AaN Kc Kl q E P Az (4579999999900000000*q):=
  AaN.lineOrder Q 5804 16480 (q*380000000) 21500000000 287785920
   (Oya q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>Rs9 (fun i=>YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
    AYr hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>AOE,?_⟩
 .intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.AOj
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
def DbF (F n j r reg n3:ℕ):ℕ:=
 (7272214036*1000000000000+1164689*F+3825793620000000*n+
  12468717120000000*j+116468850000000*r-
  700271560000000*reg-1389966140000000*n3)/1000000000000
def Fnl (F n j r reg n3:ℕ):Box:=⟨1048575,DbF F n j r reg n3,17180,339828630,by decide⟩
structure FDX (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 DP2:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 Bjw:j<=n1
 BNZ:DbF F n j r reg n3+1950*n+6000*(n1-j)<=12100*1476660+324104000
theorem Oui {F n j r k reg n3 n1:ℕ} (h:FDX F n j r k reg n3 n1):DbF F n j r reg n3<=21500000000:=by
 have:=h.BNZ
 omega
private theorem K2 (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=DbF F n j r reg n3
 1000000000000*L+700271560000000*reg+1389966140000000*n3<=
   7272214036*1000000000000+1164689*F+3825793620000000*n+
   12468717120000000*j+116468850000000*r/\
 7272214036*1000000000000+1164689*F+3825793620000000*n+
   12468717120000000*j+116468850000000*r<
   1000000000000*(L+1)+700271560000000*reg+1389966140000000*n3:=by
 dsimp only
 set S:=7272214036*1000000000000+1164689*F+3825793620000000*n+
   12468717120000000*j+116468850000000*r
 have hs:700271560000000*reg+1389966140000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-700271560000000*reg-1389966140000000*n3+700271560000000*reg+1389966140000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-700271560000000*reg-1389966140000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-700271560000000*reg-1389966140000000*n3) (b:=1000000000000) (by decide)
 unfold DbF
 constructor<;>linarith only[eq,hd1,hd2]
theorem OvL {F n j r k reg n3 n1:ℕ} (h:FDX F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.BNZ
 have many:=h.many
 have lo:=(K2 F n j r reg n3 many).2
 omega
theorem OvF {F n j r k reg n3 n1 A:ℕ} (h:FDX F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    72452129282416162500000*(n1-j)+
    (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)*reg+
    (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)*n3<=
    3*(339828630+1)*100050*F+
    2500000*((3*(339828630+1)*10150*10151-10149*10150*10151)*n+
             (3*(339828630+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (BQh 2000 (DbF F n j r reg n3+339828630*r+17180*k) 1048575)<
 Fintype.card (Col (Fnl F n j r reg n3)):=by
 have c:=CxO (Fnl F n j r reg n3)
 simp only[Fnl] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=K2 F n j r reg n3 h56
 have Abb:1048575*2000<=DbF F n j r reg n3+339828630*r+17180*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2000 (DbF F n j r reg n3+339828630*r+17180*k) 1048575 Abb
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
theorem Ou7 {w n m v db dt du ix back j l g reg a h q F E Ov:ℕ}
 (ps:IjG ((w:ℤ)-5242874) n m v db dt du ix back j l g Ov)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+220*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:50*q+Ov<=50*dt)
 (A9H:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (BXI:10000*(w-1048574+4*(a+dt+ix))+30500*1476660+9500*v<=
    E+10000*(4*db+du+4*dt+q+h)+30500*(l+j)) (degree:db<=g+a):
 FDX F n j db (db+dt+ix) reg v m/\
 5*DbF F n j db reg v<E+5*(10150*l+20000*j+2000*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=OB shape
 obtain ⟨hlo,_⟩:=K2 F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=OD back du dt
 have BSh:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=OB wf
  have h1:=Int.ofNat_le.mpr A9H
  push_cast at h1
  linarith only[h1,h0]
 have BiW:(1000000000000:ℤ)*(DbF F n j db reg v:ℤ)+700271560000000*reg+1389966140000000*v<=
   7272214036*1000000000000+1164689*F+3825793620000000*n+
   12468717120000000*j+116468850000000*db:=by exact_mod_cast hlo
 have BiY:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,OC sm jt,OB sm,OB sm,h56,jm,?_⟩,?_⟩
 .have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=OB jm
  have hq0:(0:ℤ)<=q:=by positivity
  have Tj:(0:ℤ)<=h:=by positivity
  have:(DbF F n j db reg v:ℤ)+1950*n+6000*((m-j:ℕ):ℤ)<=12100*1476660+324104000:=by
   linarith only[p2,BSh,hbk,BiW,BiY,hmZ,hq0,Tj,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 .have CMg:10000*((w:ℤ)-1048574+4*(a+dt+ix))+30500*1476660+9500*v<=
     E+10000*(4*db+du+4*dt+q+h)+30500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=OB wf
   have h1:=Int.ofNat_le.mpr BXI
   push_cast at h1
   linarith only[h1,h0]
  have B6j:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have COi:50*(q:ℤ)+Ov<=50*dt:=by exact_mod_cast gg
  have CMf:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(DbF F n j db reg v:ℤ)<E+5*(10150*l+20000*j+2000*g):=by
   linarith only[p1,BSh,hbk,BiW,BiY,CMg,B6j,COi,CMf,Int.natCast_nonneg Ov]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def Fnp (D:Mt) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\ k=[y D i]/\ (D.k i=2 \/D.k i=3 \/D.k i=1)
def EID (a:uc7) (D:Mt) (v:Option L) (k:List L):ℕ:=
 if Fnp D v k/\ 20000<=a.d.wt k then a.d.wt k-10000 else a.d.wt k
def Ci3 (a:uc7) (D:Mt) (v:Option L):uc7:=
 ⟨⟨a.d.keys,EID a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold EID
    split<;>omega⟩,a.AMp,a.word⟩
variable (a:uc7)
theorem LSj (D:Mt) (v:Option L) (k:List L):
 (a.Ci3 D v).d.wt k<=a.d.wt k:=by
 change EID a D v k<=a.d.wt k
 unfold EID
 split<;>omega
theorem Ovn (D:Mt) (v:Option L) (k:List L):
 (a.Ci3 D v).AK1 k<=a.AK1 k:=by
 have h:=a.LSj D v k
 unfold AK1 scale
 omega
theorem LS0 (D:Mt) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.Ci3 D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.Bus i) fun k _=>a.Ovn D v k
theorem HXl {i:I} (hi:D.k i=2 \/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:20000<=t):
 (a.Ci3 D (some (x i))).AK1 [y D i]=scale (t-10000):=by
 have h:Fnp D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (EID a D (some (x i)) [y D i])=_
 rw[EID,hw,ite_eq_left ⟨h,ht⟩]
theorem LSn {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.Ci3 D (some (x i))).AK1 [y D i]=scale (a.d.wt [y D i]-10000):=by
 have h:Fnp D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (EID a D (some (x i)) [y D i])=_
 rw[EID,ite_eq_left ⟨h,by omega⟩]
theorem HTj (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (AN2 ((a.Ci3 D v).AK1 k) 339828630))<=3*(339828630+1)*100050*(a.d.wt k)^2:=by
 exact ((a.Ci3 D v).DEB 339828630 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.LSj D v k) _))
theorem Ogf (D:Mt) (v:Option L):
 2500000*(6*(a.Ci3 D v).uf3 339828630)<=3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.HTj D v hj
theorem Ov9 (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.Ci3 D v).AK1 k=12100):
 2500000*(6*(a.Ci3 D v).uf3 339828630)+
  (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.Ci3 D v).AK1 j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.HTj D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have A5C:=uk8 12100 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem OwH (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.Ci3 D v).AK1 k=18000):
 2500000*(6*(a.Ci3 D v).uf3 339828630)+
  (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.Ci3 D v).AK1 j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.HTj D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have A5C:=uk8 18000 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem OwD (D:Mt) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.Ci3 D (some (x i))).uf3 339828630)+72452129282416162500000<=
  3*(339828630+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (AN2 ((a.Ci3 D v).AK1 k) 339828630))+72452129282416162500000<=
      3*(339828630+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (AN2 ((a.Ci3 D (some (x i))).AK1 [y D i]) 339828630))+_<=_
  rw[a.LSn hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-10000)=b-2000:=by change scale (a.d.wt k-10000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  .rw[heq]
   have ht:=uk8 6100 339828630 (by decide)
   rw[show (8100:ℕ)-2000=6100 by decide]
   linarith only[ht]
  .obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2000=6101+q by omega]
   have h1:=EOe (6101+q) 339828630
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.Ci3 D v).AK1 j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.HTj D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.AOj
variable {M:Finset L} {ABn:Finset I} (b:AOj U D P S r t u g ix ABn)
variable (w:CMA M U D P S r t u g)
section
abbrev CG6 (v:Option L):uc7:=(b.d v).Ci3 D v
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
def C6z (M:Finset L):b.Dnm M->Center L:=
 Sum.elim (fun z=>(b.CG6 z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 10150)
   (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 20000))
theorem Oue (M:Finset L):
 ug2.BF4 339828630 (b.C6z f h Kc Kl M)=
   (∑v∈AB9 M,(b.CG6 v).uf3 339828630)+
   ABn.card*Fintype.card (AN2 10150 339828630)+
   YX D t*Fintype.card (AN2 20000 339828630):=by
 rw[ug2.BF4,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:AB9 M) (y:(b.d x.val).d.keys),(b.C6z f h Kc Kl M (Sum.inl ⟨x,y⟩)).m=(b.CG6 x.val).AK1 y.val:=fun _ _=>rfl
 have h2:∀(a:ABn),(b.C6z f h Kc Kl M (Sum.inr (Sum.inl a))).m=10150:=fun _=>rfl
 have h3:∀(a:vA D t),(b.C6z f h Kc Kl M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(vA D t).card=YX D t:=rfl
 rw[hJ]
 have hL:(∑x_1:AB9 M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (AN2 ((b.CG6 x_1.val).AK1 x_2.val) 339828630))=
   ∑v∈AB9 M,(b.CG6 v).uf3 339828630:=by
  rw[<-Finset.sum_coe_sort (AB9 M) (fun v=>(b.CG6 v).uf3 339828630)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (AN2 ((b.CG6 i.val).AK1 k) 339828630))
 rw[hL]
include w
theorem Ovz (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3):
 2500000*(6*(∑v∈AB9 M,(b.CG6 v).uf3 339828630))+
  (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)*(regular D).card+
  (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)*D.n3+
  72452129282416162500000*(ugf D t).card<=
  3*(339828630+1)*100050*b.AUJ M:=by
 let BMP:=3*(339828630+1)*131218262500000+2500000*12099*12100*12101
 let C3:=3*(339828630+1)*190455000000000+2500000*17999*18000*18001
 let C1:ℕ:=72452129282416162500000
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
 change 2500000*(6*(∑v∈AB9 M,(b.CG6 v).uf3 339828630))+BMP*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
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
  exact (b.d _).OwD D hi1 hk hw
 rw[if_neg AMp,Nat.add_zero]
 by_cases hR:v∈R
 .have h3:v∉R3:=Finset.disjoint_left.mp AYr hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.Ya i hi
  exact (b.d (some (x i))).Ov9 D (some (x i)) mi mw ((b.d (some (x i))).HXl (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 .by_cases h3:v∈R3
  .simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.A00 i (cl i (OB hk3))).1 hk3
   exact (b.d (some (x i))).OwH D (some (x i)) mi mw ((b.d (some (x i))).HXl (D:=D) (i:=i) (.inr hk3) mw (by decide))
  .simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).Ogf D v
theorem OvB (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3) (zn:ABn.card=D.n0)
 (a:FDX (b.AUJ M) D.n0 (YX D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=Fnl (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
 ug2.BF4 B.T (b.C6z f h Kc Kl M)+
  Fintype.card (BQh 2000 (B.W+339828630*r.natDegree+17180*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply OvF a (ByU D)
 dsimp only[Fnl]
 rw[b.Oue,zn]
 have sv:=b.Ovz w cl US
 have htn:=uk8 10150 339828630 (by decide)
 have htj:=uk8 20000 339828630 (by decide)
 have hn:6*(D.n0*Fintype.card (AN2 10150 339828630))+D.n0*((10150-1)*10150*(10150+1))=D.n0*(3*10150*(10150+1)*(339828630+1)):=by
  calc 6*(D.n0*Fintype.card (AN2 10150 339828630))+D.n0*((10150-1)*10150*(10150+1))
      =D.n0*(6*Fintype.card (AN2 10150 339828630)+(10150-1)*10150*(10150+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(YX D t*Fintype.card (AN2 20000 339828630))+YX D t*((20000-1)*20000*(20000+1))=YX D t*(3*20000*(20000+1)*(339828630+1)):=by
  calc 6*(YX D t*Fintype.card (AN2 20000 339828630))+YX D t*((20000-1)*20000*(20000+1))
      =YX D t*(6*Fintype.card (AN2 20000 339828630)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-YX D t:=by have hc:=uv0 D t;clear * - hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem OvP
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈regular D):∃j,b.C6z f h Kc Kl M j=
 Apu (x i) (ι (Kc i)) (ι (Kl i)) 12100:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.Ya i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).HXl (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[C6z,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,CG6,mass,(m i hi).1,(m i hi).2]
 rfl
theorem Ovb
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.C6z f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 18000:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.A00 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).HXl (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[C6z,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,CG6,mass,(m i hi).1,(m i hi).2]
 rfl
theorem OvX
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,6100<=k/\∃j,b.C6z f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) k:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.A00 i ht).2 h1
 refine ⟨(b.CG6 (some (x i))).AK1 [y D i],by rw[CG6,uc7.LSn _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[C6z,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem OvT (i:I) (hi:i∈ABn):
 ∃j,b.C6z f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 10150:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem Ovf (i:I) (hi:i∈vA D t):
 ∃j,b.C6z f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def FIK (M:Finset L) (i:K):ℕ:=∑v∈AB9 M,(b.CG6 v).AFp i
theorem Ovv (a:udI D U P S r t u g ix XC)
 (A15:∀j∈ABn,D.k j=0) {i:K} (hi:i∈U):
 b.APv M i<=b.FIK M i+10000*good D P S t i ABn:=by
 let A:=(uff D (P i) (S i*t) t)\ABn
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈AB9 M,(if v∈V then 10000 else 0)<=10000*good D P S t i ABn:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold APv FIK
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have RA (k:List L) (h:uc7.Fnp D v k) (sc:d.Agw i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>uc7.Fnp D v k/\ d.Agw i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[AaR (Option.some.inj (hu.symm.trans hl))]
 have lim:10000*Uv.card<=(if v∈V then 10000 else 0):=by
  split
  .omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (RA k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 10000,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.Agw i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.Agw i k then uc7.EID d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.EID
 by_cases sc:d.Agw i k<;>by_cases goal:uc7.Fnp D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def EsO (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.CG6 none).ugd i
 | some v=>(b.CG6 (some v)).ugd i+ukJ T 10150 v+ukJ (vA D t) 20000 v
theorem Ovj (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.EsO T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.CG6 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[EsO,uc7.ugd,uc7.Bus,d,ukJ,no] at h
theorem Oua (M:Finset L)
 (h:FDX (b.AUJ M) D.n0 (YX D t) r.natDegree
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
 have e:=OvL h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ AaR,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem Ouu (T:Finset I) (i:K):
 b.FIK M i+5*(10150*T.card+20000*YX D t)<=
  5*(b.EsO T i none+∑v∈M,b.EsO T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=AB9 M) fun v _=>(b.CG6 v).DnD i)
 rw[<-Finset.mul_sum,B06 M (fun v=>(b.CG6 v).ugd i)] at z
 change b.FIK M i<=_ at z
 simp only[EsO,Finset.sum_add_distrib,u47 _ w.oD]
 change _<=5*((b.CG6 none).ugd i+
   ((∑v∈M,(b.CG6 (some v)).ugd i)+10150*T.card+20000*YX D t))
 omega
end
section
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
abbrev DZb (M:Finset L):=Fnl (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B->L}
theorem LSs
 (p:b.CCu f h Kc Kl M i z A T)
 (check:BG6 (b.C6z f h Kc Kl M) c)
 (v:Option L) (hv:v∈AB9 M):
 (X:L[X])^(b.EsO T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.CG6 v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.CG6 v).Dah v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[EsO,ukJ,ukJ]
  split_ifs with ht hj hj
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=AaR he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.AhT _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.LS0 _ D (some (x m)) (p.AhT _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.CG6 (some (x m))).ugd i=0:=by
    apply uc7.LS0
    rw[dry]
    exact uc7.blank.DZY (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.AMp i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  .simpa using step
include w in
theorem OwL (N:B49 L (b.DZb M)) (m:N.m=2000)
 (p:b.CCu f h Kc Kl M i z A T)
 {c:Col (b.DZb M)->L}
 (check:BG6 (b.C6z f h Kc Kl M) c) (ok:Acf c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (MG:G∣N.MG z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (O1:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.DZb M).W<b.FIK M i+5*(10150*T.card+20000*YX D t+2000*G.natDegree)):
 BfJ c z A=0:=by
 refine Adi N c ok z A G pd MG cu cv O1 M (b.EsO T i)
  (fun x hx e=>ex x (b.Ovj T i x hx e)) ?_ ?_ ?_
 .intro x hx
  exact b.LSs f h Kc Kl p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 .exact b.LSs f h Kc Kl p check none (Finset.mem_insert_self _ _)
 have:=b.Ouu w T i
 rw[m]
 omega
end
section
def HXh (M:Finset L):Prop:=
 FDX (b.AUJ M) D.n0 (YX D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem Ovr (a:udI D U P S r t u g ix XC) (ct:AYY D)
 (KX:FkI D r t u ix) (A15:∀j∈ABn,D.k j=0) (eq:ABn.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476660<=good D P S t i ABn+l+YX D t)
 (no:¬uij D r t u ix (2401+l+YX D t) k 515):
 b.HXh M/\5*(b.DZb M).W<b.FIK M i+5*(10150*l+20000*YX D t+2000*k):=by
 have ps:=KX.work a.tn _ _ lk kg no
 have A9H:=b.DE6 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at A9H
 have wf:5242874<=D.Mg:=by
  have h:=D.ARc
  norm_num[wY] at h
  omega
 refine Ou7 (a:=(S i).natDegree) ps wf (ByU D) KX.AoU.1 KX.AoU.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.GBq a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact A9H) ?_ deg
 rw[B47,cover] at er
 unfold N47.H at er
 have sw:=b.Ovv (M:=M) a A15 hi
 clear * - er ok sw
 omega
end
section
open udo (AQc)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (Tg)
def OhO (q:ℕ):AQc:=
 ⟨true,1174,10117648144,136,111,427974,12724318572,(if q=1 then 22839869564 else 39318669425),0,0⟩
theorem Ou3 {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (AYr:Disjoint z0 z1)
 (h:W+1950*z0.card+6000*z1.card<=12100*1476660+324104000)
 (k0:∀i∈z0,10150<=v i) (k1:∀i∈z1,6100<=v i) (k2:∀i:I,i∉z0→i∉z1->12100<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6050:ℤ)*((T.card:ℤ)-1476660)<=324104000:=by
 have lb (i:I):12100<=v i+(if i∈z0 then 1950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  .have h1:i∉z1:=Finset.disjoint_left.mp AYr h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  .by_cases h1:i∈z1
   .simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   .simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have ACa:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at ACa
 have c0:(∑i∈T,if i∈z0 then 1950 else 0)<=1950*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 1950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem Ojc {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (ok:b.HXh M) (z0:Finset I) (z0c:z0.card=D.n0) (AYr:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=17180)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*339828630)
 (wt:Vi Q wY<=(b.DZb M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10150<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k1:∀i∈ugf D t,6100<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k2:∀i:I,i∉z0→i∉ugf D t->12100<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 have sz:Vi Q wY<=21500000000:=wt.trans (Oui ok)
 have Ag7:=ok.BNZ
 have h1c:=uv0 D t
 have hd:Vi Q wY+1950*z0.card+6000*(ugf D t).card<=12100*1476660+324104000:=by
  rw[z0c]
  change Vi Q wY<=DbF _ _ _ _ _ _ at wt
  clear * - wt Ag7 h1c
  omega
 have AOE:AaN Kc Kl q E P Az (4579999999900000000*q):=
  AaN.lineOrder Q 6050 17180 (q*339828630) 21500000000 324104000
   (OhO q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>Ou3 (fun i=>YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
    AYr hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>AOE,?_⟩
 .intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.AOj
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
def DbG (F n j r reg n3:ℕ):ℕ:=
 (8646313542*1000000000000+1088771*F+4477454340000000*n+
  11354177810000000*j+2794570000000*r-
  377132240000000*reg-749001630000000*n3)/1000000000000
def Fnm (F n j r reg n3:ℕ):Box:=⟨1048575,DbG F n j r reg n3,18378,364799000,by decide⟩
structure FDY (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 DP2:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 Bjw:j<=n1
 BNZ:DbG F n j r reg n3+816*n+6000*(n1-j)<=12950*1476660+302108000
theorem Ouj {F n j r k reg n3 n1:ℕ} (h:FDY F n j r k reg n3 n1):DbG F n j r reg n3<=21500000000:=by
 have:=h.BNZ
 omega
private theorem K3 (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=DbG F n j r reg n3
 1000000000000*L+377132240000000*reg+749001630000000*n3<=
   8646313542*1000000000000+1088771*F+4477454340000000*n+
   11354177810000000*j+2794570000000*r/\
 8646313542*1000000000000+1088771*F+4477454340000000*n+
   11354177810000000*j+2794570000000*r<
   1000000000000*(L+1)+377132240000000*reg+749001630000000*n3:=by
 dsimp only
 set S:=8646313542*1000000000000+1088771*F+4477454340000000*n+
   11354177810000000*j+2794570000000*r
 have hs:377132240000000*reg+749001630000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-377132240000000*reg-749001630000000*n3+377132240000000*reg+749001630000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-377132240000000*reg-749001630000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-377132240000000*reg-749001630000000*n3) (b:=1000000000000) (by decide)
 unfold DbG
 constructor<;>linarith only[eq,hd1,hd2]
theorem OvM {F n j r k reg n3 n1:ℕ} (h:FDY F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.BNZ
 have many:=h.many
 have lo:=(K3 F n j r reg n3 many).2
 omega
theorem OvG {F n j r k reg n3 n1 A:ℕ} (h:FDY F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    47424768665757787500000*(n1-j)+
    (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)*reg+
    (3*(364799000+1)*112146625000000+2500000*18849*18850*18851)*n3<=
    3*(364799000+1)*100050*F+
    2500000*((3*(364799000+1)*12134*12135-12133*12134*12135)*n+
             (3*(364799000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (BQh 320 (DbG F n j r reg n3+364799000*r+18378*k) 1048575)<
 Fintype.card (Col (Fnm F n j r reg n3)):=by
 have c:=CxO (Fnm F n j r reg n3)
 simp only[Fnm] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=K3 F n j r reg n3 h56
 have Abb:1048575*320<=DbG F n j r reg n3+364799000*r+18378*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 320 (DbG F n j r reg n3+364799000*r+18378*k) 1048575 Abb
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
theorem Ou8 {w n m v db dt du ix back j l g reg a h q F E Ov:ℕ}
 (ps:IjH ((w:ℤ)-5242874) n m v db dt du ix back j l g Ov)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+220*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:50*q+Ov<=50*dt)
 (A9H:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (BXI:10000*(w-1048574+4*(a+dt+ix))+34750*1476660+9500*v<=
    E+10000*(4*db+du+4*dt+q+h)+34750*(l+j)) (degree:db<=g+a):
 FDY F n j db (db+dt+ix) reg v m/\
 5*DbG F n j db reg v<E+5*(12134*l+20000*j+320*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=OB shape
 obtain ⟨hlo,_⟩:=K3 F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=OD back du dt
 have BSh:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=OB wf
  have h1:=Int.ofNat_le.mpr A9H
  push_cast at h1
  linarith only[h1,h0]
 have BiW:(1000000000000:ℤ)*(DbG F n j db reg v:ℤ)+377132240000000*reg+749001630000000*v<=
   8646313542*1000000000000+1088771*F+4477454340000000*n+
   11354177810000000*j+2794570000000*db:=by exact_mod_cast hlo
 have BiY:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,OC sm jt,OB sm,OB sm,h56,jm,?_⟩,?_⟩
 .have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=OB jm
  have hq0:(0:ℤ)<=q:=by positivity
  have Tj:(0:ℤ)<=h:=by positivity
  have:(DbG F n j db reg v:ℤ)+816*n+6000*((m-j:ℕ):ℤ)<=12950*1476660+302108000:=by
   linarith only[p2,BSh,hbk,BiW,BiY,hmZ,hq0,Tj,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 .have CMg:10000*((w:ℤ)-1048574+4*(a+dt+ix))+34750*1476660+9500*v<=
     E+10000*(4*db+du+4*dt+q+h)+34750*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=OB wf
   have h1:=Int.ofNat_le.mpr BXI
   push_cast at h1
   linarith only[h1,h0]
  have B6j:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have COi:50*(q:ℤ)+Ov<=50*dt:=by exact_mod_cast gg
  have CMf:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(DbG F n j db reg v:ℤ)<E+5*(12134*l+20000*j+320*g):=by
   linarith only[p1,BSh,hbk,BiW,BiY,CMg,B6j,COi,CMf,Int.natCast_nonneg Ov]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def Fnq (D:Mt) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\ k=[y D i]/\ (D.k i=2 \/D.k i=3 \/D.k i=1)
def EIE (a:uc7) (D:Mt) (v:Option L) (k:List L):ℕ:=
 if Fnq D v k/\ 15750<=a.d.wt k then a.d.wt k-5750 else a.d.wt k
def Ci4 (a:uc7) (D:Mt) (v:Option L):uc7:=
 ⟨⟨a.d.keys,EIE a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold EIE
    split<;>omega⟩,a.AMp,a.word⟩
variable (a:uc7)
theorem LSk (D:Mt) (v:Option L) (k:List L):
 (a.Ci4 D v).d.wt k<=a.d.wt k:=by
 change EIE a D v k<=a.d.wt k
 unfold EIE
 split<;>omega
theorem Ovo (D:Mt) (v:Option L) (k:List L):
 (a.Ci4 D v).AK1 k<=a.AK1 k:=by
 have h:=a.LSk D v k
 unfold AK1 scale
 omega
theorem LS1 (D:Mt) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.Ci4 D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.Bus i) fun k _=>a.Ovo D v k
theorem HXm {i:I} (hi:D.k i=2 \/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:15750<=t):
 (a.Ci4 D (some (x i))).AK1 [y D i]=scale (t-5750):=by
 have h:Fnq D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (EIE a D (some (x i)) [y D i])=_
 rw[EIE,hw,ite_eq_left ⟨h,ht⟩]
theorem LSo {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.Ci4 D (some (x i))).AK1 [y D i]=scale (a.d.wt [y D i]-5750):=by
 have h:Fnq D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (EIE a D (some (x i)) [y D i])=_
 rw[EIE,ite_eq_left ⟨h,by omega⟩]
theorem HTk (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (AN2 ((a.Ci4 D v).AK1 k) 364799000))<=3*(364799000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.Ci4 D v).DEB 364799000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.LSk D v k) _))
theorem Ogg (D:Mt) (v:Option L):
 2500000*(6*(a.Ci4 D v).uf3 364799000)<=3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.HTk D v hj
theorem OwA (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.Ci4 D v).AK1 k=12950):
 2500000*(6*(a.Ci4 D v).uf3 364799000)+
  (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.Ci4 D v).AK1 j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.HTk D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have A5C:=uk8 12950 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem OwI (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.Ci4 D v).AK1 k=18850):
 2500000*(6*(a.Ci4 D v).uf3 364799000)+
  (3*(364799000+1)*112146625000000+2500000*18849*18850*18851)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.Ci4 D v).AK1 j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.HTk D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have A5C:=uk8 18850 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem OwE (D:Mt) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.Ci4 D (some (x i))).uf3 364799000)+47424768665757787500000<=
  3*(364799000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (AN2 ((a.Ci4 D v).AK1 k) 364799000))+47424768665757787500000<=
      3*(364799000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (AN2 ((a.Ci4 D (some (x i))).AK1 [y D i]) 364799000))+_<=_
  rw[a.LSo hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-5750)=b-1150:=by change scale (a.d.wt k-5750)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  .rw[heq]
   have ht:=uk8 6950 364799000 (by decide)
   rw[show (8100:ℕ)-1150=6950 by decide]
   linarith only[ht]
  .obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-1150=6951+q by omega]
   have h1:=EOe (6951+q) 364799000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.Ci4 D v).AK1 j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.HTk D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.AOj
variable {M:Finset L} {ABn:Finset I} (b:AOj U D P S r t u g ix ABn)
variable (w:CMA M U D P S r t u g)
section
abbrev CG7 (v:Option L):uc7:=(b.d v).Ci4 D v
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
def C60 (M:Finset L):b.Dnm M->Center L:=
 Sum.elim (fun z=>(b.CG7 z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 12134)
   (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 20000))
theorem Ouf (M:Finset L):
 ug2.BF4 364799000 (b.C60 f h Kc Kl M)=
   (∑v∈AB9 M,(b.CG7 v).uf3 364799000)+
   ABn.card*Fintype.card (AN2 12134 364799000)+
   YX D t*Fintype.card (AN2 20000 364799000):=by
 rw[ug2.BF4,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:AB9 M) (y:(b.d x.val).d.keys),(b.C60 f h Kc Kl M (Sum.inl ⟨x,y⟩)).m=(b.CG7 x.val).AK1 y.val:=fun _ _=>rfl
 have h2:∀(a:ABn),(b.C60 f h Kc Kl M (Sum.inr (Sum.inl a))).m=12134:=fun _=>rfl
 have h3:∀(a:vA D t),(b.C60 f h Kc Kl M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(vA D t).card=YX D t:=rfl
 rw[hJ]
 have hL:(∑x_1:AB9 M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (AN2 ((b.CG7 x_1.val).AK1 x_2.val) 364799000))=
   ∑v∈AB9 M,(b.CG7 v).uf3 364799000:=by
  rw[<-Finset.sum_coe_sort (AB9 M) (fun v=>(b.CG7 v).uf3 364799000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (AN2 ((b.CG7 i.val).AK1 k) 364799000))
 rw[hL]
include w
theorem Ov0 (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3):
 2500000*(6*(∑v∈AB9 M,(b.CG7 v).uf3 364799000))+
  (3*(364799000+1)*77984887500000+2500000*12949*12950*12951)*(regular D).card+
  (3*(364799000+1)*112146625000000+2500000*18849*18850*18851)*D.n3+
  47424768665757787500000*(ugf D t).card<=
  3*(364799000+1)*100050*b.AUJ M:=by
 let BMP:=3*(364799000+1)*77984887500000+2500000*12949*12950*12951
 let C3:=3*(364799000+1)*112146625000000+2500000*18849*18850*18851
 let C1:ℕ:=47424768665757787500000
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
 change 2500000*(6*(∑v∈AB9 M,(b.CG7 v).uf3 364799000))+BMP*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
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
  exact (b.d _).OwE D hi1 hk hw
 rw[if_neg AMp,Nat.add_zero]
 by_cases hR:v∈R
 .have h3:v∉R3:=Finset.disjoint_left.mp AYr hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.Ya i hi
  exact (b.d (some (x i))).OwA D (some (x i)) mi mw ((b.d (some (x i))).HXm (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 .by_cases h3:v∈R3
  .simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.A00 i (cl i (OB hk3))).1 hk3
   exact (b.d (some (x i))).OwI D (some (x i)) mi mw ((b.d (some (x i))).HXm (D:=D) (i:=i) (.inr hk3) mw (by decide))
  .simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).Ogg D v
theorem OvC (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3) (zn:ABn.card=D.n0)
 (a:FDY (b.AUJ M) D.n0 (YX D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=Fnm (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
 ug2.BF4 B.T (b.C60 f h Kc Kl M)+
  Fintype.card (BQh 320 (B.W+364799000*r.natDegree+18378*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply OvG a (ByU D)
 dsimp only[Fnm]
 rw[b.Ouf,zn]
 have sv:=b.Ov0 w cl US
 have htn:=uk8 12134 364799000 (by decide)
 have htj:=uk8 20000 364799000 (by decide)
 have hn:6*(D.n0*Fintype.card (AN2 12134 364799000))+D.n0*((12134-1)*12134*(12134+1))=D.n0*(3*12134*(12134+1)*(364799000+1)):=by
  calc 6*(D.n0*Fintype.card (AN2 12134 364799000))+D.n0*((12134-1)*12134*(12134+1))
      =D.n0*(6*Fintype.card (AN2 12134 364799000)+(12134-1)*12134*(12134+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(YX D t*Fintype.card (AN2 20000 364799000))+YX D t*((20000-1)*20000*(20000+1))=YX D t*(3*20000*(20000+1)*(364799000+1)):=by
  calc 6*(YX D t*Fintype.card (AN2 20000 364799000))+YX D t*((20000-1)*20000*(20000+1))
      =YX D t*(6*Fintype.card (AN2 20000 364799000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-YX D t:=by have hc:=uv0 D t;clear * - hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem OvQ
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈regular D):∃j,b.C60 f h Kc Kl M j=
 Apu (x i) (ι (Kc i)) (ι (Kl i)) 12950:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.Ya i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).HXm (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[C60,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,CG7,mass,(m i hi).1,(m i hi).2]
 rfl
theorem Ovc
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.C60 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 18850:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.A00 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).HXm (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[C60,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,CG7,mass,(m i hi).1,(m i hi).2]
 rfl
theorem OvY
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,6950<=k/\∃j,b.C60 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) k:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.A00 i ht).2 h1
 refine ⟨(b.CG7 (some (x i))).AK1 [y D i],by rw[CG7,uc7.LSo _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[C60,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem OvU (i:I) (hi:i∈ABn):
 ∃j,b.C60 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 12134:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem Ovg (i:I) (hi:i∈vA D t):
 ∃j,b.C60 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def FIL (M:Finset L) (i:K):ℕ:=∑v∈AB9 M,(b.CG7 v).AFp i
theorem Ovw (a:udI D U P S r t u g ix XC)
 (A15:∀j∈ABn,D.k j=0) {i:K} (hi:i∈U):
 b.APv M i<=b.FIL M i+5750*good D P S t i ABn:=by
 let A:=(uff D (P i) (S i*t) t)\ABn
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈AB9 M,(if v∈V then 5750 else 0)<=5750*good D P S t i ABn:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold APv FIL
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have RA (k:List L) (h:uc7.Fnq D v k) (sc:d.Agw i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>uc7.Fnq D v k/\ d.Agw i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[AaR (Option.some.inj (hu.symm.trans hl))]
 have lim:5750*Uv.card<=(if v∈V then 5750 else 0):=by
  split
  .omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (RA k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 5750,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.Agw i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.Agw i k then uc7.EIE d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.EIE
 by_cases sc:d.Agw i k<;>by_cases goal:uc7.Fnq D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def EsP (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.CG7 none).ugd i
 | some v=>(b.CG7 (some v)).ugd i+ukJ T 12134 v+ukJ (vA D t) 20000 v
theorem Ovk (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.EsP T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.CG7 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[EsP,uc7.ugd,uc7.Bus,d,ukJ,no] at h
theorem Oub (M:Finset L)
 (h:FDY (b.AUJ M) D.n0 (YX D t) r.natDegree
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
 have e:=OvM h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ AaR,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem Ouv (T:Finset I) (i:K):
 b.FIL M i+5*(12134*T.card+20000*YX D t)<=
  5*(b.EsP T i none+∑v∈M,b.EsP T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=AB9 M) fun v _=>(b.CG7 v).DnD i)
 rw[<-Finset.mul_sum,B06 M (fun v=>(b.CG7 v).ugd i)] at z
 change b.FIL M i<=_ at z
 simp only[EsP,Finset.sum_add_distrib,u47 _ w.oD]
 change _<=5*((b.CG7 none).ugd i+
   ((∑v∈M,(b.CG7 (some v)).ugd i)+12134*T.card+20000*YX D t))
 omega
end
section
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
abbrev DZc (M:Finset L):=Fnm (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B->L}
theorem LSt
 (p:b.CCu f h Kc Kl M i z A T)
 (check:BG6 (b.C60 f h Kc Kl M) c)
 (v:Option L) (hv:v∈AB9 M):
 (X:L[X])^(b.EsP T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.CG7 v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.CG7 v).Dah v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[EsP,ukJ,ukJ]
  split_ifs with ht hj hj
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=AaR he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.AhT _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.LS1 _ D (some (x m)) (p.AhT _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.CG7 (some (x m))).ugd i=0:=by
    apply uc7.LS1
    rw[dry]
    exact uc7.blank.DZY (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.AMp i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  .simpa using step
include w in
theorem OwM (N:B49 L (b.DZc M)) (m:N.m=320)
 (p:b.CCu f h Kc Kl M i z A T)
 {c:Col (b.DZc M)->L}
 (check:BG6 (b.C60 f h Kc Kl M) c) (ok:Acf c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (MG:G∣N.MG z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (O1:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.DZc M).W<b.FIL M i+5*(12134*T.card+20000*YX D t+320*G.natDegree)):
 BfJ c z A=0:=by
 refine Adi N c ok z A G pd MG cu cv O1 M (b.EsP T i)
  (fun x hx e=>ex x (b.Ovk T i x hx e)) ?_ ?_ ?_
 .intro x hx
  exact b.LSt f h Kc Kl p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 .exact b.LSt f h Kc Kl p check none (Finset.mem_insert_self _ _)
 have:=b.Ouv w T i
 rw[m]
 omega
end
section
def HXi (M:Finset L):Prop:=
 FDY (b.AUJ M) D.n0 (YX D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem Ovs (a:udI D U P S r t u g ix XC) (ct:AYY D)
 (KX:FkJ D r t u ix) (A15:∀j∈ABn,D.k j=0) (eq:ABn.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476660<=good D P S t i ABn+l+YX D t)
 (no:¬uij D r t u ix (2401+l+YX D t) k 515):
 b.HXi M/\5*(b.DZc M).W<b.FIL M i+5*(12134*l+20000*YX D t+320*k):=by
 have ps:=KX.work a.tn _ _ lk kg no
 have A9H:=b.DE6 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at A9H
 have wf:5242874<=D.Mg:=by
  have h:=D.ARc
  norm_num[wY] at h
  omega
 refine Ou8 (a:=(S i).natDegree) ps wf (ByU D) KX.AoU.1 KX.AoU.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.GBq a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact A9H) ?_ deg
 rw[B47,cover] at er
 unfold N47.H at er
 have sw:=b.Ovw (M:=M) a A15 hi
 clear * - er ok sw
 omega
end
section
open udo (AQc)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (Tg)
def OhP (q:ℕ):AQc:=
 ⟨true,1094,9828572482,140,118,427967,11862236710,(if q=1 then 21688712040 else 37447395309),0,0⟩
theorem Ou4 {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (AYr:Disjoint z0 z1)
 (h:W+816*z0.card+6000*z1.card<=12950*1476660+302108000)
 (k0:∀i∈z0,12134<=v i) (k1:∀i∈z1,6950<=v i) (k2:∀i:I,i∉z0→i∉z1->12950<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6475:ℤ)*((T.card:ℤ)-1476660)<=302108000:=by
 have lb (i:I):12950<=v i+(if i∈z0 then 816 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  .have h1:i∉z1:=Finset.disjoint_left.mp AYr h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  .by_cases h1:i∈z1
   .simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   .simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have ACa:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at ACa
 have c0:(∑i∈T,if i∈z0 then 816 else 0)<=816*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 816 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem Ojd {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (ok:b.HXi M) (z0:Finset I) (z0c:z0.card=D.n0) (AYr:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=18378)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*364799000)
 (wt:Vi Q wY<=(b.DZc M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,12134<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k1:∀i∈ugf D t,6950<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k2:∀i:I,i∉z0→i∉ugf D t->12950<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 have sz:Vi Q wY<=21500000000:=wt.trans (Ouj ok)
 have Ag7:=ok.BNZ
 have h1c:=uv0 D t
 have hd:Vi Q wY+816*z0.card+6000*(ugf D t).card<=12950*1476660+302108000:=by
  rw[z0c]
  change Vi Q wY<=DbG _ _ _ _ _ _ at wt
  clear * - wt Ag7 h1c
  omega
 have AOE:AaN Kc Kl q E P Az (4579999999900000000*q):=
  AaN.lineOrder Q 6475 18378 (q*364799000) 21500000000 302108000
   (OhP q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>Ou4 (fun i=>YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
    AYr hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>AOE,?_⟩
 .intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.AOj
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
def DbH (F n j r reg n3:ℕ):ℕ:=
 (7272211755*1000000000000+1164689*F+4568740160000000*n+
  12468712910000000*j+1683300000000*r-
  700271320000000*reg-1389965670000000*n3)/1000000000000
def Fnn (F n j r reg n3:ℕ):Box:=⟨1048575,DbH F n j r reg n3,17180,339828630,by decide⟩
structure FDZ (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 DP2:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 Bjw:j<=n1
 BNZ:DbH F n j r reg n3+762*n+6000*(n1-j)<=12100*1476660+324104000
theorem Ouk {F n j r k reg n3 n1:ℕ} (h:FDZ F n j r k reg n3 n1):DbH F n j r reg n3<=21500000000:=by
 have:=h.BNZ
 omega
private theorem K4 (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=DbH F n j r reg n3
 1000000000000*L+700271320000000*reg+1389965670000000*n3<=
   7272211755*1000000000000+1164689*F+4568740160000000*n+
   12468712910000000*j+1683300000000*r/\
 7272211755*1000000000000+1164689*F+4568740160000000*n+
   12468712910000000*j+1683300000000*r<
   1000000000000*(L+1)+700271320000000*reg+1389965670000000*n3:=by
 dsimp only
 set S:=7272211755*1000000000000+1164689*F+4568740160000000*n+
   12468712910000000*j+1683300000000*r
 have hs:700271320000000*reg+1389965670000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-700271320000000*reg-1389965670000000*n3+700271320000000*reg+1389965670000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-700271320000000*reg-1389965670000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-700271320000000*reg-1389965670000000*n3) (b:=1000000000000) (by decide)
 unfold DbH
 constructor<;>linarith only[eq,hd1,hd2]
theorem OvN {F n j r k reg n3 n1:ℕ} (h:FDZ F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.BNZ
 have many:=h.many
 have lo:=(K4 F n j r reg n3 many).2
 omega
theorem OvH {F n j r k reg n3 n1 A:ℕ} (h:FDZ F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    72452129282416162500000*(n1-j)+
    (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)*reg+
    (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)*n3<=
    3*(339828630+1)*100050*F+
    2500000*((3*(339828630+1)*11338*11339-11337*11338*11339)*n+
             (3*(339828630+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (BQh 240 (DbH F n j r reg n3+339828630*r+17180*k) 1048575)<
 Fintype.card (Col (Fnn F n j r reg n3)):=by
 have c:=CxO (Fnn F n j r reg n3)
 simp only[Fnn] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=K4 F n j r reg n3 h56
 have Abb:1048575*240<=DbH F n j r reg n3+339828630*r+17180*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 240 (DbH F n j r reg n3+339828630*r+17180*k) 1048575 Abb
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
theorem Ou9 {w n m v db dt du ix back j l g reg a h q F E Ov:ℕ}
 (ps:IjI ((w:ℤ)-5242874) n m v db dt du ix back j l g Ov)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+220*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:50*q+Ov<=50*dt)
 (A9H:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (BXI:10000*(w-1048574+4*(a+dt+ix))+30500*1476660+9500*v<=
    E+10000*(4*db+du+4*dt+q+h)+30500*(l+j)) (degree:db<=g+a):
 FDZ F n j db (db+dt+ix) reg v m/\
 5*DbH F n j db reg v<E+5*(11338*l+20000*j+240*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=OB shape
 obtain ⟨hlo,_⟩:=K4 F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=OD back du dt
 have BSh:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=OB wf
  have h1:=Int.ofNat_le.mpr A9H
  push_cast at h1
  linarith only[h1,h0]
 have BiW:(1000000000000:ℤ)*(DbH F n j db reg v:ℤ)+700271320000000*reg+1389965670000000*v<=
   7272211755*1000000000000+1164689*F+4568740160000000*n+
   12468712910000000*j+1683300000000*db:=by exact_mod_cast hlo
 have BiY:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,OC sm jt,OB sm,OB sm,h56,jm,?_⟩,?_⟩
 .have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=OB jm
  have hq0:(0:ℤ)<=q:=by positivity
  have Tj:(0:ℤ)<=h:=by positivity
  have:(DbH F n j db reg v:ℤ)+762*n+6000*((m-j:ℕ):ℤ)<=12100*1476660+324104000:=by
   linarith only[p2,BSh,hbk,BiW,BiY,hmZ,hq0,Tj,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 .have CMg:10000*((w:ℤ)-1048574+4*(a+dt+ix))+30500*1476660+9500*v<=
     E+10000*(4*db+du+4*dt+q+h)+30500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=OB wf
   have h1:=Int.ofNat_le.mpr BXI
   push_cast at h1
   linarith only[h1,h0]
  have B6j:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have COi:50*(q:ℤ)+Ov<=50*dt:=by exact_mod_cast gg
  have CMf:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(DbH F n j db reg v:ℤ)<E+5*(11338*l+20000*j+240*g):=by
   linarith only[p1,BSh,hbk,BiW,BiY,CMg,B6j,COi,CMf,Int.natCast_nonneg Ov]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def Fnr (D:Mt) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\ k=[y D i]/\ (D.k i=2 \/D.k i=3 \/D.k i=1)
def EIF (a:uc7) (D:Mt) (v:Option L) (k:List L):ℕ:=
 if Fnr D v k/\ 20000<=a.d.wt k then a.d.wt k-10000 else a.d.wt k
def Ci5 (a:uc7) (D:Mt) (v:Option L):uc7:=
 ⟨⟨a.d.keys,EIF a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold EIF
    split<;>omega⟩,a.AMp,a.word⟩
variable (a:uc7)
theorem LSl (D:Mt) (v:Option L) (k:List L):
 (a.Ci5 D v).d.wt k<=a.d.wt k:=by
 change EIF a D v k<=a.d.wt k
 unfold EIF
 split<;>omega
theorem Ovp (D:Mt) (v:Option L) (k:List L):
 (a.Ci5 D v).AK1 k<=a.AK1 k:=by
 have h:=a.LSl D v k
 unfold AK1 scale
 omega
theorem LS2 (D:Mt) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.Ci5 D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.Bus i) fun k _=>a.Ovp D v k
theorem HXn {i:I} (hi:D.k i=2 \/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:20000<=t):
 (a.Ci5 D (some (x i))).AK1 [y D i]=scale (t-10000):=by
 have h:Fnr D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (EIF a D (some (x i)) [y D i])=_
 rw[EIF,hw,ite_eq_left ⟨h,ht⟩]
theorem LSp {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.Ci5 D (some (x i))).AK1 [y D i]=scale (a.d.wt [y D i]-10000):=by
 have h:Fnr D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (EIF a D (some (x i)) [y D i])=_
 rw[EIF,ite_eq_left ⟨h,by omega⟩]
theorem HTl (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (AN2 ((a.Ci5 D v).AK1 k) 339828630))<=3*(339828630+1)*100050*(a.d.wt k)^2:=by
 exact ((a.Ci5 D v).DEB 339828630 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.LSl D v k) _))
theorem Ogh (D:Mt) (v:Option L):
 2500000*(6*(a.Ci5 D v).uf3 339828630)<=3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.HTl D v hj
theorem OwB (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.Ci5 D v).AK1 k=12100):
 2500000*(6*(a.Ci5 D v).uf3 339828630)+
  (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.Ci5 D v).AK1 j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.HTl D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have A5C:=uk8 12100 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem OwJ (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.Ci5 D v).AK1 k=18000):
 2500000*(6*(a.Ci5 D v).uf3 339828630)+
  (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)<=
  3*(339828630+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.Ci5 D v).AK1 j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.HTl D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have A5C:=uk8 18000 339828630 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem OwF (D:Mt) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.Ci5 D (some (x i))).uf3 339828630)+72452129282416162500000<=
  3*(339828630+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (AN2 ((a.Ci5 D v).AK1 k) 339828630))+72452129282416162500000<=
      3*(339828630+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (AN2 ((a.Ci5 D (some (x i))).AK1 [y D i]) 339828630))+_<=_
  rw[a.LSp hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-10000)=b-2000:=by change scale (a.d.wt k-10000)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  .rw[heq]
   have ht:=uk8 6100 339828630 (by decide)
   rw[show (8100:ℕ)-2000=6100 by decide]
   linarith only[ht]
  .obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-2000=6101+q by omega]
   have h1:=EOe (6101+q) 339828630
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.Ci5 D v).AK1 j) 339828630)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.HTl D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.AOj
variable {M:Finset L} {ABn:Finset I} (b:AOj U D P S r t u g ix ABn)
variable (w:CMA M U D P S r t u g)
section
abbrev CG8 (v:Option L):uc7:=(b.d v).Ci5 D v
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
def C61 (M:Finset L):b.Dnm M->Center L:=
 Sum.elim (fun z=>(b.CG8 z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 11338)
   (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 20000))
theorem Oug (M:Finset L):
 ug2.BF4 339828630 (b.C61 f h Kc Kl M)=
   (∑v∈AB9 M,(b.CG8 v).uf3 339828630)+
   ABn.card*Fintype.card (AN2 11338 339828630)+
   YX D t*Fintype.card (AN2 20000 339828630):=by
 rw[ug2.BF4,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:AB9 M) (y:(b.d x.val).d.keys),(b.C61 f h Kc Kl M (Sum.inl ⟨x,y⟩)).m=(b.CG8 x.val).AK1 y.val:=fun _ _=>rfl
 have h2:∀(a:ABn),(b.C61 f h Kc Kl M (Sum.inr (Sum.inl a))).m=11338:=fun _=>rfl
 have h3:∀(a:vA D t),(b.C61 f h Kc Kl M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(vA D t).card=YX D t:=rfl
 rw[hJ]
 have hL:(∑x_1:AB9 M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (AN2 ((b.CG8 x_1.val).AK1 x_2.val) 339828630))=
   ∑v∈AB9 M,(b.CG8 v).uf3 339828630:=by
  rw[<-Finset.sum_coe_sort (AB9 M) (fun v=>(b.CG8 v).uf3 339828630)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (AN2 ((b.CG8 i.val).AK1 k) 339828630))
 rw[hL]
include w
theorem Ov1 (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3):
 2500000*(6*(∑v∈AB9 M,(b.CG8 v).uf3 339828630))+
  (3*(339828630+1)*131218262500000+2500000*12099*12100*12101)*(regular D).card+
  (3*(339828630+1)*190455000000000+2500000*17999*18000*18001)*D.n3+
  72452129282416162500000*(ugf D t).card<=
  3*(339828630+1)*100050*b.AUJ M:=by
 let BMP:=3*(339828630+1)*131218262500000+2500000*12099*12100*12101
 let C3:=3*(339828630+1)*190455000000000+2500000*17999*18000*18001
 let C1:ℕ:=72452129282416162500000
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
 change 2500000*(6*(∑v∈AB9 M,(b.CG8 v).uf3 339828630))+BMP*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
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
  exact (b.d _).OwF D hi1 hk hw
 rw[if_neg AMp,Nat.add_zero]
 by_cases hR:v∈R
 .have h3:v∉R3:=Finset.disjoint_left.mp AYr hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.Ya i hi
  exact (b.d (some (x i))).OwB D (some (x i)) mi mw ((b.d (some (x i))).HXn (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 .by_cases h3:v∈R3
  .simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.A00 i (cl i (OB hk3))).1 hk3
   exact (b.d (some (x i))).OwJ D (some (x i)) mi mw ((b.d (some (x i))).HXn (D:=D) (i:=i) (.inr hk3) mw (by decide))
  .simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).Ogh D v
theorem OvD (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3) (zn:ABn.card=D.n0)
 (a:FDZ (b.AUJ M) D.n0 (YX D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=Fnn (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
 ug2.BF4 B.T (b.C61 f h Kc Kl M)+
  Fintype.card (BQh 240 (B.W+339828630*r.natDegree+17180*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply OvH a (ByU D)
 dsimp only[Fnn]
 rw[b.Oug,zn]
 have sv:=b.Ov1 w cl US
 have htn:=uk8 11338 339828630 (by decide)
 have htj:=uk8 20000 339828630 (by decide)
 have hn:6*(D.n0*Fintype.card (AN2 11338 339828630))+D.n0*((11338-1)*11338*(11338+1))=D.n0*(3*11338*(11338+1)*(339828630+1)):=by
  calc 6*(D.n0*Fintype.card (AN2 11338 339828630))+D.n0*((11338-1)*11338*(11338+1))
      =D.n0*(6*Fintype.card (AN2 11338 339828630)+(11338-1)*11338*(11338+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(YX D t*Fintype.card (AN2 20000 339828630))+YX D t*((20000-1)*20000*(20000+1))=YX D t*(3*20000*(20000+1)*(339828630+1)):=by
  calc 6*(YX D t*Fintype.card (AN2 20000 339828630))+YX D t*((20000-1)*20000*(20000+1))
      =YX D t*(6*Fintype.card (AN2 20000 339828630)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-YX D t:=by have hc:=uv0 D t;clear * - hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem OvR
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈regular D):∃j,b.C61 f h Kc Kl M j=
 Apu (x i) (ι (Kc i)) (ι (Kl i)) 12100:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.Ya i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).HXn (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[C61,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,CG8,mass,(m i hi).1,(m i hi).2]
 rfl
theorem Ovd
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.C61 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 18000:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.A00 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).HXn (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[C61,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,CG8,mass,(m i hi).1,(m i hi).2]
 rfl
theorem OvZ
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,6100<=k/\∃j,b.C61 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) k:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.A00 i ht).2 h1
 refine ⟨(b.CG8 (some (x i))).AK1 [y D i],by rw[CG8,uc7.LSp _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[C61,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem OvV (i:I) (hi:i∈ABn):
 ∃j,b.C61 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 11338:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem Ovh (i:I) (hi:i∈vA D t):
 ∃j,b.C61 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def FIM (M:Finset L) (i:K):ℕ:=∑v∈AB9 M,(b.CG8 v).AFp i
theorem Ovx (a:udI D U P S r t u g ix XC)
 (A15:∀j∈ABn,D.k j=0) {i:K} (hi:i∈U):
 b.APv M i<=b.FIM M i+10000*good D P S t i ABn:=by
 let A:=(uff D (P i) (S i*t) t)\ABn
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈AB9 M,(if v∈V then 10000 else 0)<=10000*good D P S t i ABn:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold APv FIM
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have RA (k:List L) (h:uc7.Fnr D v k) (sc:d.Agw i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>uc7.Fnr D v k/\ d.Agw i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[AaR (Option.some.inj (hu.symm.trans hl))]
 have lim:10000*Uv.card<=(if v∈V then 10000 else 0):=by
  split
  .omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (RA k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 10000,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.Agw i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.Agw i k then uc7.EIF d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.EIF
 by_cases sc:d.Agw i k<;>by_cases goal:uc7.Fnr D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def EsQ (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.CG8 none).ugd i
 | some v=>(b.CG8 (some v)).ugd i+ukJ T 11338 v+ukJ (vA D t) 20000 v
theorem Ovl (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.EsQ T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.CG8 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[EsQ,uc7.ugd,uc7.Bus,d,ukJ,no] at h
theorem Ouc (M:Finset L)
 (h:FDZ (b.AUJ M) D.n0 (YX D t) r.natDegree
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
 have e:=OvN h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ AaR,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem Ouw (T:Finset I) (i:K):
 b.FIM M i+5*(11338*T.card+20000*YX D t)<=
  5*(b.EsQ T i none+∑v∈M,b.EsQ T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=AB9 M) fun v _=>(b.CG8 v).DnD i)
 rw[<-Finset.mul_sum,B06 M (fun v=>(b.CG8 v).ugd i)] at z
 change b.FIM M i<=_ at z
 simp only[EsQ,Finset.sum_add_distrib,u47 _ w.oD]
 change _<=5*((b.CG8 none).ugd i+
   ((∑v∈M,(b.CG8 (some v)).ugd i)+11338*T.card+20000*YX D t))
 omega
end
section
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
abbrev DZd (M:Finset L):=Fnn (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B->L}
theorem LSu
 (p:b.CCu f h Kc Kl M i z A T)
 (check:BG6 (b.C61 f h Kc Kl M) c)
 (v:Option L) (hv:v∈AB9 M):
 (X:L[X])^(b.EsQ T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.CG8 v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.CG8 v).Dah v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[EsQ,ukJ,ukJ]
  split_ifs with ht hj hj
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=AaR he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.AhT _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.LS2 _ D (some (x m)) (p.AhT _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.CG8 (some (x m))).ugd i=0:=by
    apply uc7.LS2
    rw[dry]
    exact uc7.blank.DZY (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.AMp i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  .simpa using step
include w in
theorem OwN (N:B49 L (b.DZd M)) (m:N.m=240)
 (p:b.CCu f h Kc Kl M i z A T)
 {c:Col (b.DZd M)->L}
 (check:BG6 (b.C61 f h Kc Kl M) c) (ok:Acf c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (MG:G∣N.MG z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (O1:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.DZd M).W<b.FIM M i+5*(11338*T.card+20000*YX D t+240*G.natDegree)):
 BfJ c z A=0:=by
 refine Adi N c ok z A G pd MG cu cv O1 M (b.EsQ T i)
  (fun x hx e=>ex x (b.Ovl T i x hx e)) ?_ ?_ ?_
 .intro x hx
  exact b.LSu f h Kc Kl p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 .exact b.LSu f h Kc Kl p check none (Finset.mem_insert_self _ _)
 have:=b.Ouw w T i
 rw[m]
 omega
end
section
def HXj (M:Finset L):Prop:=
 FDZ (b.AUJ M) D.n0 (YX D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem Ovt (a:udI D U P S r t u g ix XC) (ct:AYY D)
 (KX:FkK D r t u ix) (A15:∀j∈ABn,D.k j=0) (eq:ABn.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476660<=good D P S t i ABn+l+YX D t)
 (no:¬uij D r t u ix (2401+l+YX D t) k 515):
 b.HXj M/\5*(b.DZd M).W<b.FIM M i+5*(11338*l+20000*YX D t+240*k):=by
 have ps:=KX.work a.tn _ _ lk kg no
 have A9H:=b.DE6 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at A9H
 have wf:5242874<=D.Mg:=by
  have h:=D.ARc
  norm_num[wY] at h
  omega
 refine Ou9 (a:=(S i).natDegree) ps wf (ByU D) KX.AoU.1 KX.AoU.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.GBq a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact A9H) ?_ deg
 rw[B47,cover] at er
 unfold N47.H at er
 have sw:=b.Ovx (M:=M) a A15 hi
 clear * - er ok sw
 omega
end
section
open udo (AQc)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (Tg)
def OhQ (q:ℕ):AQc:=
 ⟨true,1174,10117648144,136,111,427974,12724318572,(if q=1 then 22839869564 else 39318669425),0,0⟩
theorem Ou5 {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (AYr:Disjoint z0 z1)
 (h:W+762*z0.card+6000*z1.card<=12100*1476660+324104000)
 (k0:∀i∈z0,11338<=v i) (k1:∀i∈z1,6100<=v i) (k2:∀i:I,i∉z0→i∉z1->12100<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6050:ℤ)*((T.card:ℤ)-1476660)<=324104000:=by
 have lb (i:I):12100<=v i+(if i∈z0 then 762 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  .have h1:i∉z1:=Finset.disjoint_left.mp AYr h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  .by_cases h1:i∈z1
   .simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   .simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have ACa:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at ACa
 have c0:(∑i∈T,if i∈z0 then 762 else 0)<=762*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 762 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem Oje {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (ok:b.HXj M) (z0:Finset I) (z0c:z0.card=D.n0) (AYr:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=17180)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*339828630)
 (wt:Vi Q wY<=(b.DZd M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,11338<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k1:∀i∈ugf D t,6100<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k2:∀i:I,i∉z0→i∉ugf D t->12100<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 have sz:Vi Q wY<=21500000000:=wt.trans (Ouk ok)
 have Ag7:=ok.BNZ
 have h1c:=uv0 D t
 have hd:Vi Q wY+762*z0.card+6000*(ugf D t).card<=12100*1476660+324104000:=by
  rw[z0c]
  change Vi Q wY<=DbH _ _ _ _ _ _ at wt
  clear * - wt Ag7 h1c
  omega
 have AOE:AaN Kc Kl q E P Az (4579999999900000000*q):=
  AaN.lineOrder Q 6050 17180 (q*339828630) 21500000000 324104000
   (OhQ q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>Ou5 (fun i=>YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
    AYr hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>AOE,?_⟩
 .intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.AOj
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
def DbI (F n j r reg n3:ℕ):ℕ:=
 (7827612244*1000000000000+1133482*F+3803580880000000*n+
  12010229480000000*j+113348200000000*r-
  562552530000000*reg-1116791150000000*n3)/1000000000000
def Fno (F n j r reg n3:ℕ):Box:=⟨1048575,DbI F n j r reg n3,17653,364799000,by decide⟩
structure FDa (F n j r k reg n3 n1:ℕ):Prop where
 n0:n<=15000
 joint:j<=10000
 DP2:r<=k
 extra:k<=10933
 many:reg+n3<=2097152
 Bjw:j<=n1
 BNZ:DbI F n j r reg n3+1950*n+6000*(n1-j)<=12450*1476660+302028000
theorem Oul {F n j r k reg n3 n1:ℕ} (h:FDa F n j r k reg n3 n1):DbI F n j r reg n3<=21500000000:=by
 have:=h.BNZ
 omega
private theorem K5 (F n j r reg n3:ℕ) (h56:reg+n3<=2097152):
 let L:=DbI F n j r reg n3
 1000000000000*L+562552530000000*reg+1116791150000000*n3<=
   7827612244*1000000000000+1133482*F+3803580880000000*n+
   12010229480000000*j+113348200000000*r/\
 7827612244*1000000000000+1133482*F+3803580880000000*n+
   12010229480000000*j+113348200000000*r<
   1000000000000*(L+1)+562552530000000*reg+1116791150000000*n3:=by
 dsimp only
 set S:=7827612244*1000000000000+1133482*F+3803580880000000*n+
   12010229480000000*j+113348200000000*r
 have hs:562552530000000*reg+1116791150000000*n3<=S:=by dsimp only[S];linarith only[h56]
 have eq:S-562552530000000*reg-1116791150000000*n3+562552530000000*reg+1116791150000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-562552530000000*reg-1116791150000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-562552530000000*reg-1116791150000000*n3) (b:=1000000000000) (by decide)
 unfold DbI
 constructor<;>linarith only[eq,hd1,hd2]
theorem OvO {F n j r k reg n3 n1:ℕ} (h:FDa F n j r k reg n3 n1):
 F<=14000000000000000:=by
 have up:=h.BNZ
 have many:=h.many
 have lo:=(K5 F n j r reg n3 many).2
 omega
theorem OvI {F n j r k reg n3 n1 A:ℕ} (h:FDa F n j r k reg n3 n1)
 (shape:reg+n+n1+n3=2097152)
 (a:2500000*(6*A)+
    65757118046637787500000*(n1-j)+
    (3*(364799000+1)*109736137500000+2500000*12449*12450*12451)*reg+
    (3*(364799000+1)*158647875000000+2500000*18349*18350*18351)*n3<=
    3*(364799000+1)*100050*F+
    2500000*((3*(364799000+1)*10500*10501-10499*10500*10501)*n+
             (3*(364799000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (BQh 2000 (DbI F n j r reg n3+364799000*r+17653*k) 1048575)<
 Fintype.card (Col (Fno F n j r reg n3)):=by
 have c:=CxO (Fno F n j r reg n3)
 simp only[Fno] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=K5 F n j r reg n3 h56
 have Abb:1048575*2000<=DbI F n j r reg n3+364799000*r+17653*k+1:=by linarith only[a,hhi,h56]
 have mw:=u2u 2000 (DbI F n j r reg n3+364799000*r+17653*k) 1048575 Abb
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
theorem OvA {w n m v db dt du ix back j l g reg a h q F E Ov:ℕ}
 (ps:IjJ ((w:ℤ)-5242874) n m v db dt du ix back j l g Ov)
 (wf:5242874<=w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+220*dt+90*n+183*ix<=1640000) (few:n<=15000)
 (jt:j<=dt) (jm:j<=m) (sl:h<=4*ix) (gg:50*q+Ov<=50*dt)
 (A9H:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (BXI:10000*(w-1048574+4*(a+dt+ix))+32250*1476660+9500*v<=
    E+10000*(4*db+du+4*dt+q+h)+32250*(l+j)) (degree:db<=g+a):
 FDa F n j db (db+dt+ix) reg v m/\
 5*DbI F n j db reg v<E+5*(10500*l+20000*j+2000*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v<=2097152:=OB shape
 obtain ⟨hlo,_⟩:=K5 F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)<=(back-(du+9*dt):ℕ):=OD back du dt
 have BSh:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n<=
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=OB wf
  have h1:=Int.ofNat_le.mpr A9H
  push_cast at h1
  linarith only[h1,h0]
 have BiW:(1000000000000:ℤ)*(DbI F n j db reg v:ℤ)+562552530000000*reg+1116791150000000*v<=
   7827612244*1000000000000+1133482*F+3803580880000000*n+
   12010229480000000*j+113348200000000*db:=by exact_mod_cast hlo
 have BiY:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,OC sm jt,OB sm,OB sm,h56,jm,?_⟩,?_⟩
 .have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=OB jm
  have hq0:(0:ℤ)<=q:=by positivity
  have Tj:(0:ℤ)<=h:=by positivity
  have:(DbI F n j db reg v:ℤ)+1950*n+6000*((m-j:ℕ):ℤ)<=12450*1476660+302028000:=by
   linarith only[p2,BSh,hbk,BiW,BiY,hmZ,hq0,Tj,Int.natCast_nonneg (m-j)]
  exact_mod_cast this
 .have CMg:10000*((w:ℤ)-1048574+4*(a+dt+ix))+32250*1476660+9500*v<=
     E+10000*(4*db+du+4*dt+q+h)+32250*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=OB wf
   have h1:=Int.ofNat_le.mpr BXI
   push_cast at h1
   linarith only[h1,h0]
  have B6j:(h:ℤ)<=4*ix:=by exact_mod_cast sl
  have COi:50*(q:ℤ)+Ov<=50*dt:=by exact_mod_cast gg
  have CMf:(db:ℤ)<=g+a:=by exact_mod_cast degree
  have:5*(DbI F n j db reg v:ℤ)<E+5*(10500*l+20000*j+2000*g):=by
   linarith only[p1,BSh,hbk,BiW,BiY,CMg,B6j,COi,CMf,Int.natCast_nonneg Ov]
  exact_mod_cast this
end
noncomputable section
namespace uc7
def Fns (D:Mt) (v:Option L) (k:List L):Prop:=
 ∃ i:I,v=some (x i)/\ k=[y D i]/\ (D.k i=2 \/D.k i=3 \/D.k i=1)
def EIG (a:uc7) (D:Mt) (v:Option L) (k:List L):ℕ:=
 if Fns D v k/\ 18250<=a.d.wt k then a.d.wt k-8250 else a.d.wt k
def Ci6 (a:uc7) (D:Mt) (v:Option L):uc7:=
 ⟨⟨a.d.keys,EIG a D v,a.d.pos,by
    intro k hk
    have h:=a.d.unit k hk
    unfold EIG
    split<;>omega⟩,a.AMp,a.word⟩
variable (a:uc7)
theorem LSm (D:Mt) (v:Option L) (k:List L):
 (a.Ci6 D v).d.wt k<=a.d.wt k:=by
 change EIG a D v k<=a.d.wt k
 unfold EIG
 split<;>omega
theorem Ovq (D:Mt) (v:Option L) (k:List L):
 (a.Ci6 D v).AK1 k<=a.AK1 k:=by
 have h:=a.LSm D v k
 unfold AK1 scale
 omega
theorem LS3 (D:Mt) (v:Option L) {i:K} (h:a.ugd i=0):
 (a.Ci6 D v).ugd i=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[<-h]
 exact Finset.sum_le_sum (s:=a.Bus i) fun k _=>a.Ovq D v k
theorem HXo {i:I} (hi:D.k i=2 \/D.k i=3) {t:ℕ}
 (hw:a.d.wt [y D i]=t) (ht:18250<=t):
 (a.Ci6 D (some (x i))).AK1 [y D i]=scale (t-8250):=by
 have h:Fns D (some (x i)) [y D i]:=⟨i,rfl,rfl,hi.imp_right Or.inl⟩
 change scale (EIG a D (some (x i)) [y D i])=_
 rw[EIG,hw,ite_eq_left ⟨h,ht⟩]
theorem LSq {i:I} (hi:D.k i=1) (hw:40500<=a.d.wt [y D i]):
 (a.Ci6 D (some (x i))).AK1 [y D i]=scale (a.d.wt [y D i]-8250):=by
 have h:Fns D (some (x i)) [y D i]:=⟨i,rfl,rfl,Or.inr (Or.inr hi)⟩
 change scale (EIG a D (some (x i)) [y D i])=_
 rw[EIG,ite_eq_left ⟨h,by omega⟩]
theorem HTm (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys):
 2500000*(6*Fintype.card (AN2 ((a.Ci6 D v).AK1 k) 364799000))<=3*(364799000+1)*100050*(a.d.wt k)^2:=by
 exact ((a.Ci6 D v).DEB 364799000 hk).trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.LSm D v k) _))
theorem Ogi (D:Mt) (v:Option L):
 2500000*(6*(a.Ci6 D v).uf3 364799000)<=3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum (s:=a.d.keys) fun j hj=>a.HTm D v hj
theorem OwC (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500) (hm:(a.Ci6 D v).AK1 k=12450):
 2500000*(6*(a.Ci6 D v).uf3 364799000)+
  (3*(364799000+1)*109736137500000+2500000*12449*12450*12451)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.Ci6 D v).AK1 j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.HTm D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have A5C:=uk8 12450 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem OwK (D:Mt) (v:Option L) {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000) (hm:(a.Ci6 D v).AK1 k=18350):
 2500000*(6*(a.Ci6 D v).uf3 364799000)+
  (3*(364799000+1)*158647875000000+2500000*18349*18350*18351)<=
  3*(364799000+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.Ci6 D v).AK1 j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.HTm D v (Finset.mem_of_mem_erase hi))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have A5C:=uk8 18350 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem OwG (D:Mt) {i:I} (hi:D.k i=1) (hk:[y D i]∈a.d.keys)
 (hw:40500<=a.d.wt [y D i]):
 2500000*(6*(a.Ci6 D (some (x i))).uf3 364799000)+65757118046637787500000<=
  3*(364799000+1)*100050*a.d.cost:=by
 let k:List L:=[y D i]
 let v:=some (x i)
 have hx:2500000*(6*Fintype.card (AN2 ((a.Ci6 D v).AK1 k) 364799000))+65757118046637787500000<=
      3*(364799000+1)*100050*(a.d.wt k)^2:=by
  change 2500000*(6*Fintype.card (AN2 ((a.Ci6 D (some (x i))).AK1 [y D i]) 364799000))+_<=_
  rw[a.LSq hi hw]
  change 40500<=a.d.wt k at hw
  obtain ⟨b,he⟩:=(a.d.unit k hk).2
  have hs:scale (a.d.wt [y D i]-8250)=b-1650:=by change scale (a.d.wt k-8250)=_;unfold scale;omega
  rw[hs,he]
  by_cases heq:b=8100
  .rw[heq]
   have ht:=uk8 6450 364799000 (by decide)
   rw[show (8100:ℕ)-1650=6450 by decide]
   linarith only[ht]
  .obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (show 8101<=b by omega)
   rw[hq,show 8101+q-1650=6451+q by omega]
   have h1:=EOe (6451+q) 364799000
   linarith only[h1,Nat.zero_le q,Nat.zero_le (q^2)]
 unfold uf3 AL1.cost
 change 2500000*(6*(∑j∈a.d.keys,Fintype.card (AN2 ((a.Ci6 D v).AK1 j) 364799000)))+_<=_
 rw[<-Finset.add_sum_erase _ _ hk,<-Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun j hj=>a.HTm D v (Finset.mem_of_mem_erase hj))
 rw[<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at h
 dsimp only[k,v] at h hx
 linarith only[h,hx]
end uc7
namespace udI.AOj
variable {M:Finset L} {ABn:Finset I} (b:AOj U D P S r t u g ix ABn)
variable (w:CMA M U D P S r t u g)
section
abbrev CG9 (v:Option L):uc7:=(b.d v).Ci6 D v
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
def C62 (M:Finset L):b.Dnm M->Center L:=
 Sum.elim (fun z=>(b.CG9 z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 10500)
   (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 20000))
theorem Ouh (M:Finset L):
 ug2.BF4 364799000 (b.C62 f h Kc Kl M)=
   (∑v∈AB9 M,(b.CG9 v).uf3 364799000)+
   ABn.card*Fintype.card (AN2 10500 364799000)+
   YX D t*Fintype.card (AN2 20000 364799000):=by
 rw[ug2.BF4,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:AB9 M) (y:(b.d x.val).d.keys),(b.C62 f h Kc Kl M (Sum.inl ⟨x,y⟩)).m=(b.CG9 x.val).AK1 y.val:=fun _ _=>rfl
 have h2:∀(a:ABn),(b.C62 f h Kc Kl M (Sum.inr (Sum.inl a))).m=10500:=fun _=>rfl
 have h3:∀(a:vA D t),(b.C62 f h Kc Kl M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,<-add_assoc]
 have hJ:(vA D t).card=YX D t:=rfl
 rw[hJ]
 have hL:(∑x_1:AB9 M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (AN2 ((b.CG9 x_1.val).AK1 x_2.val) 364799000))=
   ∑v∈AB9 M,(b.CG9 v).uf3 364799000:=by
  rw[<-Finset.sum_coe_sort (AB9 M) (fun v=>(b.CG9 v).uf3 364799000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (AN2 ((b.CG9 i.val).AK1 k) 364799000))
 rw[hL]
include w
theorem Ov2 (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3):
 2500000*(6*(∑v∈AB9 M,(b.CG9 v).uf3 364799000))+
  (3*(364799000+1)*109736137500000+2500000*12449*12450*12451)*(regular D).card+
  (3*(364799000+1)*158647875000000+2500000*18349*18350*18351)*D.n3+
  65757118046637787500000*(ugf D t).card<=
  3*(364799000+1)*100050*b.AUJ M:=by
 let BMP:=3*(364799000+1)*109736137500000+2500000*12449*12450*12451
 let C3:=3*(364799000+1)*158647875000000+2500000*18349*18350*18351
 let C1:ℕ:=65757118046637787500000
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
 change 2500000*(6*(∑v∈AB9 M,(b.CG9 v).uf3 364799000))+BMP*(regular D).card+C3*D.n3+C1*(ugf D t).card<=_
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
  exact (b.d _).OwG D hi1 hk hw
 rw[if_neg AMp,Nat.add_zero]
 by_cases hR:v∈R
 .have h3:v∉R3:=Finset.disjoint_left.mp AYr hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.Ya i hi
  exact (b.d (some (x i))).OwC D (some (x i)) mi mw ((b.d (some (x i))).HXo (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) mw (by decide))
 .by_cases h3:v∈R3
  .simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.A00 i (cl i (OB hk3))).1 hk3
   exact (b.d (some (x i))).OwK D (some (x i)) mi mw ((b.d (some (x i))).HXo (D:=D) (i:=i) (.inr hk3) mw (by decide))
  .simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d v).Ogi D v
theorem OvE (cl:∀i,2<=D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i<=3) (zn:ABn.card=D.n0)
 (a:FDa (b.AUJ M) D.n0 (YX D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=Fno (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
 ug2.BF4 B.T (b.C62 f h Kc Kl M)+
  Fintype.card (BQh 2000 (B.W+364799000*r.natDegree+17653*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply OvI a (ByU D)
 dsimp only[Fno]
 rw[b.Ouh,zn]
 have sv:=b.Ov2 w cl US
 have htn:=uk8 10500 364799000 (by decide)
 have htj:=uk8 20000 364799000 (by decide)
 have hn:6*(D.n0*Fintype.card (AN2 10500 364799000))+D.n0*((10500-1)*10500*(10500+1))=D.n0*(3*10500*(10500+1)*(364799000+1)):=by
  calc 6*(D.n0*Fintype.card (AN2 10500 364799000))+D.n0*((10500-1)*10500*(10500+1))
      =D.n0*(6*Fintype.card (AN2 10500 364799000)+(10500-1)*10500*(10500+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(YX D t*Fintype.card (AN2 20000 364799000))+YX D t*((20000-1)*20000*(20000+1))=YX D t*(3*20000*(20000+1)*(364799000+1)):=by
  calc 6*(YX D t*Fintype.card (AN2 20000 364799000))+YX D t*((20000-1)*20000*(20000+1))
      =YX D t*(6*Fintype.card (AN2 20000 364799000)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 have card:(ugf D t).card=D.n1-YX D t:=by have hc:=uv0 D t;clear * - hc;omega
 rw[card] at sv
 linarith only[sv,hn,hj]
theorem OvS
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈regular D):∃j,b.C62 f h Kc Kl M j=
 Apu (x i) (ι (Kc i)) (ι (Kl i)) 12450:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.Ya i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).HXo (D:=D) (i:=i) (.inl (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[C62,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,CG9,mass,(m i hi).1,(m i hi).2]
 rfl
theorem Ove
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.C62 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 18350:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.A00 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 have mass:=(b.d (some (x i))).HXo (D:=D) (i:=i) (.inr (Finset.mem_filter.mp hi).2) E (by decide)
 simp only[C62,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,CG9,mass,(m i hi).1,(m i hi).2]
 rfl
theorem Ova
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (Kc i))/\h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,6450<=k/\∃j,b.C62 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) k:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.A00 i ht).2 h1
 refine ⟨(b.CG9 (some (x i))).AK1 [y D i],by rw[CG9,uc7.LSq _ h1 E];unfold scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[C62,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem OvW (i:I) (hi:i∈ABn):
 ∃j,b.C62 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 10500:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem Ovi (i:I) (hi:i∈vA D t):
 ∃j,b.C62 f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def FIN (M:Finset L) (i:K):ℕ:=∑v∈AB9 M,(b.CG9 v).AFp i
theorem Ovy (a:udI D U P S r t u g ix XC)
 (A15:∀j∈ABn,D.k j=0) {i:K} (hi:i∈U):
 b.APv M i<=b.FIN M i+8250*good D P S t i ABn:=by
 let A:=(uff D (P i) (S i*t) t)\ABn
 let V:=A.image (fun j=>some (x j))
 have sub:∑v∈AB9 M,(if v∈V then 8250 else 0)<=8250*good D P S t i ABn:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Finset.card_image_le (s:=A) (f:=fun j=>some (x j))))
  exact Finset.card_le_card (fun j hj=>(Finset.mem_filter.mp hj).2)
 refine le_trans ?_ (Nat.add_le_add_left sub _)
 unfold APv FIN
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 let d:=b.d v
 have RA (k:List L) (h:uc7.Fns D v k) (sc:d.Agw i k):v∈V:=by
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
 let Uv:=d.d.keys.filter fun k=>uc7.Fns D v k/\ d.Agw i k
 have count:Uv.card<=1:=by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  obtain ⟨u,hu,rfl,_⟩:=(Finset.mem_filter.mp hk).2.1
  obtain ⟨l,hl,rfl,_⟩:=(Finset.mem_filter.mp hj).2.1
  rw[AaR (Option.some.inj (hu.symm.trans hl))]
 have lim:8250*Uv.card<=(if v∈V then 8250 else 0):=by
  split
  .omega
  next nh=>
   have eq:Uv=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact nh (RA k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
   simp[eq]
 refine le_trans ?_ (Nat.add_le_add_left lim _)
 rw[uc7.points,uc7.points,mul_comm 8250,<-smul_eq_mul,<-Finset.sum_const]
 unfold Uv
 rw[Finset.sum_filter]
 change (∑k∈d.d.keys,if d.Agw i k then d.d.wt k else 0)<=
  (∑k∈d.d.keys,if d.Agw i k then uc7.EIG d D v k else 0)+_
 rw[<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 unfold uc7.EIG
 by_cases sc:d.Agw i k<;>by_cases goal:uc7.Fns D v k<;>
   simp only[sc,goal,and_true,and_false,true_and,false_and,ite_true,ite_false]<;>
   (try split)<;>omega
def EsR (T:Finset I) (i:K):Option L->ℕ
 | none=>(b.CG9 none).ugd i
 | some v=>(b.CG9 (some v)).ugd i+ukJ T 10500 v+ukJ (vA D t) 20000 v
theorem Ovm (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.EsR T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.CG9 (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[EsR,uc7.ugd,uc7.Bus,d,ukJ,no] at h
theorem Oud (M:Finset L)
 (h:FDa (b.AUJ M) D.n0 (YX D t) r.natDegree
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
 have e:=OvO h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ AaR,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card<=_
 omega
include w in
theorem Oux (T:Finset I) (i:K):
 b.FIN M i+5*(10500*T.card+20000*YX D t)<=
  5*(b.EsR T i none+∑v∈M,b.EsR T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=AB9 M) fun v _=>(b.CG9 v).DnD i)
 rw[<-Finset.mul_sum,B06 M (fun v=>(b.CG9 v).ugd i)] at z
 change b.FIN M i<=_ at z
 simp only[EsR,Finset.sum_add_distrib,u47 _ w.oD]
 change _<=5*((b.CG9 none).ugd i+
   ((∑v∈M,(b.CG9 (some v)).ugd i)+10500*T.card+20000*YX D t))
 omega
end
section
variable (f h:Option L->List L->L[X]) (Kc Kl:I->K)
abbrev DZe (M:Finset L):=Fno (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B->L}
theorem LSv
 (p:b.CCu f h Kc Kl M i z A T)
 (check:BG6 (b.C62 f h Kc Kl M) c)
 (v:Option L) (hv:v∈AB9 M):
 (X:L[X])^(b.EsR T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.CG9 v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.CG9 v).Dah v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[EsR,ukJ,ukJ]
  split_ifs with ht hj hj
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=AaR he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.AhT _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[uc7.LS3 _ D (some (x m)) (p.AhT _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  .obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.CG9 (some (x m))).ugd i=0:=by
    apply uc7.LS3
    rw[dry]
    exact uc7.blank.DZY (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.AMp i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  .simpa using step
include w in
theorem OwO (N:B49 L (b.DZe M)) (m:N.m=2000)
 (p:b.CCu f h Kc Kl M i z A T)
 {c:Col (b.DZe M)->L}
 (check:BG6 (b.C62 f h Kc Kl M) c) (ok:Acf c N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (MG:G∣N.MG z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (O1:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.DZe M).W<b.FIN M i+5*(10500*T.card+20000*YX D t+2000*G.natDegree)):
 BfJ c z A=0:=by
 refine Adi N c ok z A G pd MG cu cv O1 M (b.EsR T i)
  (fun x hx e=>ex x (b.Ovm T i x hx e)) ?_ ?_ ?_
 .intro x hx
  exact b.LSv f h Kc Kl p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 .exact b.LSv f h Kc Kl p check none (Finset.mem_insert_self _ _)
 have:=b.Oux w T i
 rw[m]
 omega
end
section
def HXk (M:Finset L):Prop:=
 FDa (b.AUJ M) D.n0 (YX D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem Ovu (a:udI D U P S r t u g ix XC) (ct:AYY D)
 (KX:FkL D r t u ix) (A15:∀j∈ABn,D.k j=0) (eq:ABn.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l<=D.n0) (kg:k<=r.natDegree) (deg:r.natDegree<=k+(S i).natDegree)
 (ok:1476660<=good D P S t i ABn+l+YX D t)
 (no:¬uij D r t u ix (2401+l+YX D t) k 515):
 b.HXk M/\5*(b.DZe M).W<b.FIN M i+5*(10500*l+20000*YX D t+2000*k):=by
 have ps:=KX.work a.tn _ _ lk kg no
 have A9H:=b.DE6 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at A9H
 have wf:5242874<=D.Mg:=by
  have h:=D.ARc
  norm_num[wY] at h
  omega
 refine OvA (a:=(S i).natDegree) ps wf (ByU D) KX.AoU.1 KX.AoU.2
  (ulf D a.tn) (unK D t) b.lc (ubQ.GBq a.trs.1 a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact A9H) ?_ deg
 rw[B47,cover] at er
 unfold N47.H at er
 have sw:=b.Ovy (M:=M) a A15 hi
 clear * - er ok sw
 omega
end
section
open udo (AQc)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (Tg)
def OhR (q:ℕ):AQc:=
 ⟨true,1094,9828572482,140,118,427967,11859100540,(if q=1 then 21685575870 else 37442691054),0,0⟩
theorem Ou6 {W:ℕ} {T z0 z1:Finset I} (v:I->ℕ)
 (AYr:Disjoint z0 z1)
 (h:W+1950*z0.card+6000*z1.card<=12450*1476660+302028000)
 (k0:∀i∈z0,10500<=v i) (k1:∀i∈z1,6450<=v i) (k2:∀i:I,i∉z0→i∉z1->12450<=v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(6225:ℤ)*((T.card:ℤ)-1476660)<=302028000:=by
 have lb (i:I):12450<=v i+(if i∈z0 then 1950 else 0)+(if i∈z1 then 6000 else 0):=by
  by_cases h0:i∈z0
  .have h1:i∉z1:=Finset.disjoint_left.mp AYr h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  .by_cases h1:i∈z1
   .simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   .simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have ACa:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at ACa
 have c0:(∑i∈T,if i∈z0 then 1950 else 0)<=1950*z0.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 1950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 6000 else 0)<=6000*z1.card:=by
  rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 6000 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[<-Nat.cast_sum]
 omega
theorem Ojf {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
 {E:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (ok:b.HXk M) (z0:Finset I) (z0c:z0.card=D.n0) (AYr:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree<=17653)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree<=q*364799000)
 (wt:Vi Q wY<=(b.DZe M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,10500<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k1:∀i∈ugf D t,6450<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k2:∀i:I,i∉z0→i∉ugf D t->12450<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 have sz:Vi Q wY<=21500000000:=wt.trans (Oul ok)
 have Ag7:=ok.BNZ
 have h1c:=uv0 D t
 have hd:Vi Q wY+1950*z0.card+6000*(ugf D t).card<=12450*1476660+302028000:=by
  rw[z0c]
  change Vi Q wY<=DbI _ _ _ _ _ _ at wt
  clear * - wt Ag7 h1c
  omega
 have AOE:AaN Kc Kl q E P Az (4579999999900000000*q):=
  AaN.lineOrder Q 6225 17653 (q*364799000) 21500000000 302028000
   (OhR q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>Ou6 (fun i=>YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
    AYr hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>AOE,?_⟩
 .intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
