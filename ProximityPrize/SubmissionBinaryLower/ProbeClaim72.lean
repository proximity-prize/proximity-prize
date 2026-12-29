import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.ProbeHasse72
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uxY
open ucw Polynomial ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high7
local notation "Lo" => linear η low7
local notation "E" => denom S 1
local notation "Sq" => (Hi^(2^1))
private theorem highD : (Hi).natDegree=4096:=
 udv η high7 12 (by decide) (by decide +kernel)
def Grant (S:Source F) (t:ℕ):Prop:=
 ∀i:ℕ,512*(hasseD i S.J S.e).natDegree<=1024*S.e.natDegree+t
private theorem zeroL (v:List BF64):(linear η v).coeff 0=0:=by
 by_contra ne
 obtain ⟨j,hj⟩:=usv η v 0 ne
 exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
private theorem grant (f:Frame S 512 4096 Hi Lo p)
 {q:F[X]} (sp:Sparse q) (zq:q.coeff 0=0)
 {t:ℕ} (eq:(S.U+E*q).natDegree=(E).natDegree+t):Grant S t:=by
 let M:=Hi^(2^9)+Lo+q
 have sm:Sparse M:=(((ueW η high7).twist 9).add (ueW η low7)).add sp
 have mz:M.coeff 0=0:=by
  unfold M;rw[coeff_add,coeff_add,coeff_zero_eq_eval_zero,eval_pow,<-coeff_zero_eq_eval_zero,zeroL,zeroL,zq,zero_pow (by decide),add_zero,add_zero]
 have mp:∀n,M.coeff n≠0->∃r:ℕ,n=2^r:=by
  intro n ne
  exact sm n (Nat.pos_of_ne_zero (fun h=>ne (h.symm ▸ mz))) ne
 have de:(E).natDegree=512*S.e.natDegree:=by rw[denom_deg,one_mul,f.len]
 have id:S.J^(2^(7+2))=M*S.e^(2^(7+2))+(S.U+E*q):=by
  unfold M denom
  rw[f.ej,add_pow_char_pow _ _ 2,mul_pow,f.eu,f.len,pow_one]
  change Hi^(2^9)*S.e^512+p^512=(Hi^(2^9)+Lo+q)*S.e^512+(Lo*S.e^512+p^512+S.e^512*q)
  ring_nf
  simp only [CharTwo.two_eq_zero (R:=F[X]),mul_zero,add_zero,zero_add]
 intro i
 have h:=uAg9 M S.J S.e _ 7 i mp id (by omega)
 omega
private theorem us (f:Frame S 512 4096 Hi Lo p):Pattern 512 E S.U Lo:=by
 simpa [jet] using f.jet_pattern (ueW η low7) 0 1 (by decide)
private theorem sc {q:F[X]} (sq:Sparse q) (b:F):Sparse (C b*q):=by
 intro i hi hn
 rw[coeff_C_mul] at hn
 exact sq i hi (right_ne_zero_of_mul hn)
private theorem clip (f:Frame S 512 4096 Hi Lo p) {u q:F[X]} {v:ℕ}
 (hu:u.natDegree=(E).natDegree+v) (hq:q.natDegree=v) (hv:0<v) :
 ∃ z:F,z≠0 /\ (u+E*(C z*q)).natDegree<(E).natDegree+v:=by
 have qn:q≠0:=by intro h;rw[h,natDegree_zero] at hq;omega
 have un:u≠0:=by intro h;rw[h,natDegree_zero] at hu;omega
 have eqn:E*q≠0:=mul_ne_zero (denom_ne S 1 f.en) qn
 have dq:(E*q).natDegree=(E).natDegree+v:=by rw[natDegree_mul (denom_ne _ _ f.en) qn,hq]
 let z:= -u.leadingCoeff/(E*q).leadingCoeff
 refine ⟨z,div_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr un)) (leadingCoeff_ne_zero.mpr eqn),?_⟩
 rw[mul_left_comm]
 have le:(u+C z*(E*q)).natDegree<=(E).natDegree+v:=
  (natDegree_add_le _ _).trans (max_le hu.le ((natDegree_C_mul_le _ _).trans dq.le))
 by_contra! h
 have eq:=le_antisymm le h
 have n:u+C z*(E*q)≠0:=by intro hn;rw[hn,natDegree_zero] at eq;omega
 have nz:(u+C z*(E*q)).coeff (u+C z*(E*q)).natDegree≠0:=leadingCoeff_ne_zero.mpr n
 apply nz
 rw[eq,coeff_add,coeff_C_mul,show (E*q).coeff ((E).natDegree+v)=(E*q).leadingCoeff by rw[<-dq];rfl,
   show u.coeff ((E).natDegree+v)=u.leadingCoeff by rw[<-hu];rfl,
   div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr eqn),add_neg_cancel]
private theorem prod {a c:ℕ} {u:F[X]} (f:Frame S 512 4096 Hi Lo p)
 (b:Packed S a 0 c u):Packed S a (1*S.ℓ) c (E*u):=by
 simpa only [zero_add,add_zero] using (f.denom_pack 1).mul b
private theorem axes {a c t:ℕ} {v:F[X]} (f:Frame S 512 4096 Hi Lo p)
 (a0:Packed S a 0 c 1) (pv:Packed S a (1*S.ℓ) c v) (ht:0<t)
 (dv:v.natDegree=(E).natDegree+t):Axis S a (1*S.ℓ) c (512*S.e.natDegree) t:=by
 have dn:(E).natDegree=512*S.e.natDegree:=by rw[denom_deg,f.len,one_mul]
 have pk:=prod η f a0
 rw[mul_one] at pk
 exact ⟨⟨E,denom_ne _ _ f.en,dn,pk⟩,⟨v,by intro hv;rw[hv,natDegree_zero] at dv;omega,by rw[dv,dn],pv⟩⟩
private theorem step (t:ℕ) (ht:0<t) {v g:F[X]} (pt:Pattern 512 E v g)
 (dv:v.natDegree=(E).natDegree+t):512∣t \/ t<=256 /\ ∃ j,t=2^j:=by
 by_cases h:512∣t
 ·exact .inl h
 obtain ⟨j,rfl⟩:=pt.degree _ dv ht h
 have h8:j<=8:=by by_contra! b;exact h (pow_dvd_pow 2 (show 9<=j by omega))
 exact .inr ⟨Nat.pow_le_pow_right (by decide:0<2) h8,_,rfl⟩
private theorem axisQ {a c t:ℕ} {v q:F[X]} (f:Frame S 512 4096 Hi Lo p)
 (a0:Packed S a 0 c 1) (pv:Packed S a 0 c v) (ht:15<t)
 (diff:(v-q).natDegree<=15)
 (dv:(S.U+E*q).natDegree=(E).natDegree+t):Axis S a (1*S.ℓ) c (512*S.e.natDegree) t:=by
 have uw:Packed S 0 (1*S.ℓ) 0 S.U:=by simpa [jet] using f.jet_pack (show 1<=1 by decide)
 have au:=a0.mul uw
 simp only [add_zero,zero_add,one_mul] at au
 have a':Packed S a (1*S.ℓ) c S.U:=by simpa using au
 refine axes η f a0 (a'.add (prod η f pv)) (by omega) ?_
 have d:(E*(v-q)).natDegree<(S.U+E*q).natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  omega
 rw[show S.U+E*v=S.U+E*q+E*(v-q) by ring,natDegree_add_eq_left_of_natDegree_lt d,dv]
private theorem lower (f:Frame S 512 4096 Hi Lo p) {v:F[X]} {z:F}
 (pt:Pattern 512 E v (Lo+C z*Hi)):(E).natDegree+128<=v.natDegree:=by
 by_contra! bad
 have nt:=leadingCoeff_ne_zero.mpr (denom_ne S 1 f.en)
 have off (i:ℕ) (lo:128<=2^i) (hi:2^i<512):
   η (atIndex low7 i)+z*η (atIndex high7 i)=0:=by
  have np:¬512∣2^i:=by have :=pow_pos (by decide:0<(2:ℕ)) i;omega
  have eq:=pt.at_off (2^i) np
  rw[coeff_eq_zero_of_natDegree_lt (by omega),coeff_add,coeff_C_mul,uek,uek] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left nt
 have h1:=off 7 (by decide) (by decide)
 have h2:=off 8 (by decide) (by decide)
 have ne:atIndex low7 7*atIndex high7 8≠atIndex low7 8*atIndex high7 7:=by decide +kernel
 apply ne
 apply η.injective
 rw[map_mul,map_mul]
 linear_combination η (atIndex high7 8)*h1-η (atIndex high7 7)*h2
theorem single (f:Frame S 512 4096 Hi Lo p) {c:ℕ} {T:F[X]} (ht:T.natDegree<=15)
 (a0:Packed S 1 0 c 1) (a1:Packed S 1 0 c (Hi+T))
 (dy:S.U.natDegree=512*S.e.natDegree+4096):
 ∃t:ℕ,128<=t/\t<4096/\(512∣t \/ t=128 \/ t=256) /\
 Axis S 1 (1*S.ℓ) c (512*S.e.natDegree) t /\ Grant S t:=by
 have de:(E).natDegree=512*S.e.natDegree:=by rw[denom_deg,one_mul,f.len]
 obtain ⟨z,_,hz⟩:=clip η f (u:=S.U) (by rw[de,dy]) (highD η) (by decide)
 have sp:=sc (ueW η high7) z
 have pt:=(us η f).add (f.pattern sp 1)
 have low:=lower η f pt
 let t:=(S.U+E*(C z*Hi)).natDegree-(E).natDegree
 have dt:(S.U+E*(C z*Hi)).natDegree=(E).natDegree+t:=by unfold t;omega
 refine ⟨t,by omega,by omega,?_,axisQ η f a0 (a1.scale z) (by omega) ?_ dt,
  grant η f sp (by rw[coeff_C_mul,zeroL,mul_zero]) dt⟩
 ·rcases step t (by omega) pt dt with d|⟨u,j,hj⟩
  ·exact .inl d
  by_cases hj7:j<=7
  ·have l:2^j<=128:=Nat.pow_le_pow_right (by decide:0<2) hj7
   omega
  have l:256<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (show 8<=j by omega)
  omega
 ·rw[mul_add,add_sub_cancel_left]
  exact (natDegree_C_mul_le _ _).trans ht
private def vec6:List BF64:=[elt 0x2cc8cf5dbb142e5b,elt 0x5aee122b95183bc9,elt 0x333953d115cfa3c5]
private theorem lower2 (f:Frame S 512 4096 Hi Lo p) {v:F[X]} {z a:F} (nz:z≠0)
 (pt:Pattern 512 E v (Lo+(C z*Sq+C a*Hi))):(E).natDegree+64<=v.natDegree:=by
 have hh:readVec η 6 vec6 Sq=1:=by
  rw[ujc,ui0,show dot 6 vec6 (shift 1 high7)=1 by decide +kernel,map_one]
 have hj:readVec η 6 vec6 Hi=0:=by
  rw[ui0,show dot 6 vec6 high7=0 by decide +kernel,map_zero]
 have hu:readVec η 6 vec6 Lo=0:=by
  rw[ui0,show dot 6 vec6 low7=0 by decide +kernel,map_zero]
 by_contra! sm
 have eq:readVec η 6 vec6 (Lo+(C z*Sq+C a*Hi))=readVec η 6 vec6 0:=by
  apply read_agree
  intro i lo hi
  change i<6+3 at hi
  have m:(2:ℕ)^i<512:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hi
  have np: ¬512∣2^i:=fun u=> (not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
  have ll:64<=(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
  have top:v.coeff ((E).natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have c0:= (pt.at_off _ np).symm.trans top
  rw[coeff_zero]
  exact (mul_eq_zero.mp c0).resolve_left (leadingCoeff_ne_zero.mpr (denom_ne _ _ f.en))
 rw[read_add,read_add,read_scale,read_scale,hh,hj,hu,mul_zero,mul_one,zero_add,add_zero,read_zero] at eq
 contradiction
theorem double (f:Frame S 512 4096 Hi Lo p) {c:ℕ}
 (a0:Packed S 1 0 c 1) (a1:Packed S 1 0 c Hi)
 (dy:S.U.natDegree=512*S.e.natDegree+8192):
 ∃t:ℕ,64<=t/\t<8192/\t≠4096 /\(512∣t \/ t=64 \/ t=128 \/ t=256) /\
 Axis S 2 (1*S.ℓ) (2*c) (512*S.e.natDegree) t /\ Grant S t:=by
 have de:(E).natDegree=512*S.e.natDegree:=by rw[denom_deg,one_mul,f.len]
 have ds:(Sq).natDegree=8192:=by rw[natDegree_pow,highD];decide
 obtain ⟨z,nz,hz⟩:=clip η f (u:=S.U) (by rw[de,dy]) ds (by decide)
 have aux:∃a:F,(S.U+E*(C z*Sq+C a*Hi)).natDegree<(E).natDegree+8192 /\
     (S.U+E*(C z*Sq+C a*Hi)).natDegree≠(E).natDegree+4096:=by
  by_cases eq:(S.U+E*(C z*Sq)).natDegree=(E).natDegree+4096
  ·obtain ⟨a,_,ha⟩:=clip η f eq (highD η) (by decide)
   refine ⟨a,?_⟩
   rw[mul_add,<-add_assoc]
   omega
  exact ⟨0,by simp only[map_zero,zero_mul,add_zero];exact ⟨hz,eq⟩⟩
 obtain ⟨a,hv,hn⟩:=aux
 let q:=C z*Sq+C a*Hi
 have sp:Sparse q:=(sc ((ueW η high7).twist 1) z).add (sc (ueW η high7) a)
 have pt:=(us η f).add (f.pattern sp 1)
 have low:=lower2 η f nz pt
 have qz:q.coeff 0=0:=by
  unfold q
  rw[coeff_add,coeff_C_mul,coeff_C_mul,coeff_zero_eq_eval_zero,eval_pow,<-coeff_zero_eq_eval_zero,zeroL,
   zero_pow (by decide),mul_zero,mul_zero,add_zero]
 let t:=(S.U+E*q).natDegree-(E).natDegree
 have dt:(S.U+E*q).natDegree=(E).natDegree+t:=by unfold t;omega
 change (S.U+E*q).natDegree<(E).natDegree+8192 at hv
 change (S.U+E*q).natDegree≠(E).natDegree+4096 at hn
 change (E).natDegree+64<=(S.U+E*q).natDegree at low
 have l:Packed S 2 0 (2*c) 1:=by simpa only[one_pow,mul_one,mul_zero] using a0.pow 2
 have s:Packed S 2 0 (2*c) Sq:=by simpa only[mul_one,mul_zero,pow_one] using a1.pow 2
 have h:Packed S 2 0 (2*c) Hi:=by simpa only[mul_one,two_mul] using a1.mul a0
 have pq:Packed S 2 0 (2*c) q:=(s.scale z).add (h.scale a)
 refine ⟨t,by omega,by omega,by omega,?_,axisQ η f l pq (by omega) (by simp) dt,grant η f sp qz dt⟩
 rcases step t (by omega) pt dt with d|⟨u,j,hj⟩
 ·exact .inl d
 by_cases hj6:j<=6
 ·have l:2^j<=64:=Nat.pow_le_pow_right (by decide:0<2) hj6
  omega
 by_cases hj7:j=7
 ·subst j;omega
 have l:256<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (show 8<=j by omega)
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.uxY
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw ufC
section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem pr32_75 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+32) (cc:p.natDegree<=63)
 (tail:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Cut S ((37*S.U.natDegree+1000)/100):=by
 obtain ⟨_,u⟩:=axes72 f hd 32 63 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:Axis S 1 256 63 (256*S.e.natDegree) (256*r):=
   uArP (b:=0) f hd sp ld (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact rect72 u v 75 15 255 256 _ 5 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases g':¬4∣r
 ·exact rect72 u v 75 15 511 256 _ 4 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases g'':¬8∣r
 ·exact rect72 u v 75 7 1023 256 _ 3 (r/4) rfl (by omega) (by use r/8;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 exact rect72 u v 75 3 2047 256 _ 2 3 rfl (by omega) (by decide) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
theorem pr16_75 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+16) (cc:p.natDegree<=63)
 (tail:(p+C a*(Polynomial.X^16*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+8<(p+C a*(Polynomial.X^16*S.e)).natDegree)
 (ne:(p+C a*(Polynomial.X^16*S.e)).natDegree≠S.e.natDegree+12):
 Cut S ((37*S.U.natDegree+1000)/100):=by
 obtain ⟨_,u⟩:=axes72 f hd 16 63 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^16*S.e)).natDegree by omega)
 have v:Axis S 1 512 63 (512*S.e.natDegree) (512*r):=
   uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact rect72 u v 75 7 511 256 _ 3 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases ev:4∣r
 ·omega
 exact rect72 u v 75 3 1023 256 _ 2 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
end
def Cases75 (z y m d:ℤ):Prop:=
 y<=5376\/16384<=y\/(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y)\/(y=4*z+8192/\4096<=d)\/(y=4*z+4096/\2048<=d)\/(y=4*z+4096/\1024<=d/\4*m<=7600+y)\/(y=4*z+12288/\16*m<=69631+y)\/(y<=6912/\4*z+2048<=y)
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem pass75 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 Cases75 z y m d:=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain ⟨j,hj⟩:=usv η high6 0 ne
  exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 unfold Cases75
 by_cases yu:y<=5376
 ·left;assumption
 right
 by_cases yl:16384<=y
 ·left;assumption
 right
 have easy (h:Cut S ((37*S.U.natDegree+1000)/100)): (y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y):=by
  have hh:=bound _ h
  omega
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 ·by_cases hy:y<=9344
  ·obtain ⟨a,b⟩:=f.u4e hd (by decide) 36 (by omega)
   have hn:(linear η high6)≠0:=by intro eq;rw[eq,natDegree_zero] at hd;omega
   have u:Axis S 1 0 36 0 8192:=⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨_,hn,hd,b⟩⟩
   have v:Axis S 0 256 0 (256*S.e.natDegree) 128:=(f.axes rfl (c:=72) (by omega) (by omega)).2
   have hh:=bound _ (rect72 u v 9 63 127 181 ((4*S.U.natDegree+1500)/10) 6 1 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inl ⟨hy,by omega⟩
  have hh:=bound _ (smallLayer f hd le (rank72 η) 1386 11 (B:=(17770+3*S.U.natDegree)/11) (by omega) (by decide) (by decide) (by omega) (by omega))
  exact .inr (.inl ⟨by omega,by omega⟩)
 obtain ⟨s,pd⟩:=Nat.exists_eq_add_of_le lt.le
 have deg:S.U.natDegree=256*p.natDegree:=by omega
 by_cases ne:¬16∣s
 ·by_cases hy:y<=9344
  ·obtain ⟨u,v⟩:=axes72 f hd s 36 pd (by omega) (by omega)
   by_cases gg0:¬2∣s
   ·have hh:=bound _ (rect72 u v 10 31 255 146 ((4*S.U.natDegree+1500)/10) 5 (s/1) rfl (by omega) (by use s/2;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨hy,by omega⟩
   by_cases gg1:¬4∣s
   ·have hh:=bound _ (rect72 u v 10 15 511 103 ((4*S.U.natDegree+1500)/10) 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨hy,by omega⟩
   by_cases gg2:¬8∣s
   ·have hh:=bound _ (rect72 u v 10 7 1023 65 ((4*S.U.natDegree+1500)/10) 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨hy,by omega⟩
   by_cases lo:y<=6912
   ·exact .inr (.inr (.inr (.inr (.inr (.inr ⟨lo,by omega⟩)))))
   have hh:=bound _ (rect72 u v 11 3 2047 40 ((4*S.U.natDegree+1500)/10) 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inl ⟨hy,by omega⟩
  obtain ⟨u,v⟩:=axes72 f hd s 63 pd (by omega) (by omega)
  by_cases gg0:¬2∣s
  ·have hh:=bound _ (rect72 u v 12 31 255 105 ((17770+3*S.U.natDegree)/11) 5 (s/1) rfl (by omega) (by use s/2;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  by_cases gg1:¬4∣s
  ·have hh:=bound _ (rect72 u v 11 15 511 81 ((17770+3*S.U.natDegree)/11) 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  by_cases gg2:¬8∣s
  ·have hh:=bound _ (rect72 u v 11 7 1023 57 ((17770+3*S.U.natDegree)/11) 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  have hh:=bound _ (rect72 u v 9 3 2047 31 ((17770+3*S.U.natDegree)/11) 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
  exact .inr (.inl ⟨by omega,by omega⟩)
 by_cases eq:s=32
 ·subst s
  obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
  ·refine Or.inr (Or.inr (Or.inl ⟨by omega,reb 4096 (Or.inr (Or.inr rfl)) (by omega) ?_⟩))
   intro i
   have hh:=uAqA f sp hz (Or.inr rfl) (by decide) lo i
   omega
  exact (easy (pr32_75 f hd sp ld pd (by omega) tail hi)).imp_right Or.inl
 by_cases e:s=16
 ·subst s
  obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+8)
  ·refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,reb 2048 (Or.inr (Or.inl rfl)) (by omega) ?_⟩)))
   intro i
   have hh:=uAqA f sp hz (Or.inl rfl) (by decide) lo i
   omega
  by_cases e12:(p+C a*(Polynomial.X^16*S.e)).natDegree=S.e.natDegree+12
  ·have dr:1024<=d:=by
    refine reb 1024 (Or.inl rfl) (by omega) ?_
    intro i
    have hh:=uAqA f sp hz (Or.inl rfl) (by decide) (le_of_eq e12) i
    omega
   refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,dr,?_⟩))))
   by_cases e36:p.natDegree<=36
   ·obtain ⟨u,_⟩:=axes72 f hd 16 36 pd (by decide) (by omega)
    have v:Axis S 1 512 36 (512*S.e.natDegree) (512*12):=
     uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) e12 (by decide)
    have hh:=bound _ (rect72 u v 17 3 2047 53 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    omega
   by_cases e46:p.natDegree<=46
   ·obtain ⟨u,_⟩:=axes72 f hd 16 46 pd (by decide) (by omega)
    have v:Axis S 1 512 46 (512*S.e.natDegree) (512*12):=
     uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) e12 (by decide)
    have hh:=bound _ (rect72 u v 21 3 2047 57 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    omega
   obtain ⟨u,_⟩:=axes72 f hd 16 63 pd (by decide) (by omega)
   have v:Axis S 1 512 63 (512*S.e.natDegree) (512*12):=
    uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) e12 (by decide)
   have hh:=bound _ (rect72 u v 18 3 2047 46 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   omega
  exact (easy (pr16_75 f hd sp ld pd (by omega) tail hi e12)).imp_right Or.inl
 have he:s=48:=by omega
 obtain ⟨u,v⟩:=axes72 f hd s 63 pd (by omega) (by omega)
 have hh:=bound _ (rect72 u v 8 1 4095 16 ((69631+S.U.natDegree)/16) 1 3 rfl (by omega) (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
 exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))))
end
def Cases (z y m d:ℤ):Prop:=
 ( y<=7000 \/ 13568<=y \/ 11*m<=20480+3*y \/
 (4*z+8192<=y /\ 4096<=d) \/ (4*z+4096<=y /\ y<=8448) \/
 (4*z+4096<=y /\ y<=8960 /\ 15*m<=61439+y /\ 1024<=d) \/
 (4*z+4096<=y /\ 9216<=y /\ 15*m<=61439+y /\ 1024<=d) \/
 (4*z+4096<=y /\ 9472<=y /\ 15*m<=61439+y) \/
 (4*z+4096<=y /\ 10240<=y /\ 13*m<=53247+y)) /\
 (y<=5376\/16384<=y\/(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y)\/(y=4*z+8192/\4096<=d)\/(y=4*z+4096/\2048<=d)\/(y=4*z+4096/\1024<=d/\4*m<=7600+y)\/(y=4*z+12288/\16*m<=69631+y)\/(y<=6912/\4*z+2048<=y))
theorem gain72 (f:ℕ->ℤ) (y z:ℤ) (nn:0<=y-4*z)
 (cap:∀i,f i<=8*z+(y-4*z)):
 ∃d:ℤ,0<=d /\ 0<=y-4*z-d /\ (∀i,f i<=8*z+(y-4*z-d)) /\
 (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d):=by
 by_cases a:4*z+4096<=y /\ ∀i,f i<=8*z+(y-4*z-4096)
 ·exact ⟨4096,by decide,by omega,a.2,by intros;omega⟩
 by_cases c:4*z+2048<=y /\ ∀i,f i<=8*z+(y-4*z-2048)
 ·refine ⟨2048,by decide,by omega,c.2,?_⟩
  rintro k (rfl|rfl|rfl) low ok
  ·decide
  ·exact le_rfl
  ·exact False.elim (a ⟨low,ok⟩)
 by_cases b:4*z+1024<=y /\ ∀i,f i<=8*z+(y-4*z-1024)
 ·refine ⟨1024,by decide,by omega,b.2,?_⟩
  rintro k (rfl|rfl|rfl) low ok
  ·exact le_rfl
  ·exact False.elim (c ⟨low,ok⟩)
  ·exact False.elim (a ⟨low,ok⟩)
 refine ⟨0,by decide,by omega,by simpa using cap,?_⟩
 rintro k (rfl|rfl|rfl) low ok
 ·exact False.elim (b ⟨low,ok⟩)
 ·exact False.elim (c ⟨low,ok⟩)
 ·exact False.elim (a ⟨low,ok⟩)
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem pass72 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 Cases z y m d:=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain ⟨j,hj⟩:=usv η high6 0 ne
  exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 unfold Cases
 refine ⟨?_,pass75 η f z y m d ze ye bound reb⟩
 by_cases yu:y<=7000
 ·left;assumption
 right
 by_cases yl:13568<=y
 ·left;assumption
 right
 have narrow (ht:Cut S ((20480+3*S.U.natDegree)/11)):11*m<=20480+3*y:=by
  have:=bound _ ht
  omega
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 ·left
  exact narrow (smallLayer f hd le (rank72 η) 1166 11 (by omega) (by decide) (by decide) (by omega) (by omega))
 obtain ⟨s,pd⟩:=Nat.exists_eq_add_of_le lt.le
 by_cases ne:¬16∣s
 ·exact Or.inl (narrow (uAi8 f hd s pd (by omega) (by omega) ne (by omega)))
 by_cases eq:s=32
 ·subst s
  obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
  ·refine Or.inr (Or.inl ⟨by omega,reb 4096 (Or.inr (Or.inr rfl)) (by omega) ?_⟩)
   intro i
   have hh:=uAqA f sp hz (Or.inr rfl) (by decide) lo i
   omega
  exact .inl (narrow (uCR3 f hd sp ld pd (by omega) tail hi))
 have cases: s=16\/s=48:=by omega
 by_cases far:40<=p.natDegree
 ·have hh:=bound _ (base48 f hd s pd cases (by omega))
  exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))))
 have t:=bound _ (base16 f hd s pd cases (by omega))
 have e:s=16:=by omega
 subst s
 by_cases high:37<=p.natDegree
 ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩)))))
 by_cases early:p.natDegree<=33
 ·exact .inr (.inr (.inl ⟨by omega,by omega⟩))
 obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+12)
 ·have drop:1024<=d:=by
   refine reb 1024 (Or.inl rfl) (by omega) ?_
   intro i
   have hh:=uAqA f sp hz (Or.inl rfl) (by decide) lo i
   omega
  right;right;right
  obtain small|big:=le_or_gt p.natDegree 35
  ·exact .inl ⟨by omega,by omega,by omega,drop⟩
  exact .inr (.inl ⟨by omega,by omega,by omega,drop⟩)
 exact .inl (narrow (uCR2 f hd sp ld pd (by omega) tail hi))
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ubl ubY ucB ubQ ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uA9U (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L) (d:ℤ):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let H:ℤ:=((2^j:ℕ):ℤ)
  (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-k))->k<=d)-> min H 2048=64->Cases z y (Mass (A.secondG B) U sites) d:=by
 intro U y z H reb hh
 have hj:j=6:=by
  have hp:((2^j:ℕ):ℤ)=64:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^6:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 by_cases big:16384<=y
 ·exact ⟨Or.inr (.inl (by omega)),Or.inr (.inl big)⟩
 have ld: (linear emb low6).natDegree=128:=udv emb low6 7 ujt.1 ujt.2
 have hd: (linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
 obtain ⟨S,a,f,ej,_,dy,_,dz,bound⟩:=uAHP A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) ld split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change Frame S 256 8192 (linear emb high6) (linear emb low6) a at f
 have de:S.e=e:=by
  have dx:=A.u0d B 6 J e gd ed (linear emb low6) (linear emb high6) ld split6
  change U.natDegree=max (128+4*B.den.natDegree) (256*(J+linear emb high6*e).natDegree) at dx
  have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  have eq:linear emb high6*(S.e-e)=J+linear emb high6*e-a:=by
   rw[<-ej,f.ej]
   linear_combination -(linear emb high6*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb high6≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb high6*e) a)
  rw[<-eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y at big
  omega
 apply pass72 emb f z y _ d (by unfold z;omega) (by unfold y;omega)
   (fun t ht=>bound t (f.witness ht))
 intro k ok low cap
 apply reb k ok low
 intro i
 change 256*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
 rw[hasseD_map,natDegree_map_eq_of_injective (algebraMap K L).injective,<-ej,<-de]
 exact cap i
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ucG.umB
def Cuts72 (z y m d:ℚ):Prop:=
 ( y<=7000 \/ 13568<=y \/ 11*m<=20480+3*y \/
 (4*z+8192<=y /\ 4096<=d) \/ (4*z+4096<=y /\ y<=8448) \/
 (4*z+4096<=y /\ y<=8960 /\ 15*m<=61439+y /\ 1024<=d) \/
 (4*z+4096<=y /\ 9216<=y /\ 15*m<=61439+y /\ 1024<=d) \/
 (4*z+4096<=y /\ 9472<=y /\ 15*m<=61439+y) \/
 (4*z+4096<=y /\ 10240<=y /\ 13*m<=53247+y)) /\
 (y<=5376\/16384<=y\/(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y)\/(y=4*z+8192/\4096<=d)\/(y=4*z+4096/\2048<=d)\/(y=4*z+4096/\1024<=d/\4*m<=7600+y)\/(y=4*z+12288/\16*m<=69631+y)\/(y<=6912/\4*z+2048<=y))
def uAnw (P:ℤ) (sel:FifthJet.Trial) (z y Δ S W:ℚ):Prop:=
  4*S+42*P<=21*(8*z+(y-4*z))+12*max 0 Δ /\
  match sel with
  | .psi => 2*W+10*P<=28*z+5*(y-4*z)+2*max 0 Δ
  | .aux => 2*W+10*P<=36*z+5*(y-4*z)
  | .skip => 2*W<=0
theorem uAZ9 {P z y Δ d S W:ℤ} {sel:FifthJet.Trial}
 (extra:2*P<=d)
 (g:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (p:2*W<=sel.umu z (y-4*z-d) Δ):
 uAnw P sel z y Δ S W:=by
 constructor
 ·exact_mod_cast (show 4*S+42*P<=21*(8*z+(y-4*z))+12*max 0 Δ by omega)
 ·cases sel <;> simp only [FifthJet.Trial.umu] at p
  ·exact_mod_cast (show 2*W+10*P<=28*z+5*(y-4*z)+2*max 0 Δ by omega)
  ·exact_mod_cast (show 2*W+10*P<=36*z+5*(y-4*z) by omega)
  ·exact_mod_cast p
theorem plus72 (f:ℕ->ℤ) (y z t:ℤ) (nn:0<=t) (bound:4*z+t<=y)
 (cap:∀i,f i<=8*z+(y-4*z-t)):
 ∃d:ℤ,0<=d /\ 0<=y-4*z-d /\ (∀i,f i<=8*z+(y-4*z-d)) /\
 (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d) /\ t<=d:=by
 obtain ⟨d,dn,rest,ok,top⟩:=gain72 f y z (by omega) (fun i=>(cap i).trans (by omega))
 refine ⟨max d t,by omega,by omega,?_,fun k h a b=>(top k h a b).trans (le_max_left _ _),le_max_right _ _⟩
 intro i
 have h:=ok i
 have g:=cap i
 omega
def ujI (P:ℤ) (sel:FifthJet.Trial) (z y j Δ S W:ℚ):Prop:=
 uAnw P sel z y Δ S W /\
 (P=64->sel=.psi->∃ d:ℚ,
   4*S+21*d<=21*(8*z+(y-4*z))+12*max 0 Δ /\
   2*W+5*d<=28*z+5*(y-4*z)+2*max 0 Δ /\
   Cuts72 z y j d)
theorem uDGY {P z y j Δ d S W:ℤ} {sel:FifthJet.Trial}
 (g:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (p:2*W<=sel.umu z (y-4*z-d) Δ)
 (extra:2*P<=d) (yes:P=64->Cases z y j d):ujI P sel z y j Δ S W:=by
 refine ⟨uAZ9 extra g p,?_⟩
 intro eq ψ
 subst sel
 simp only [FifthJet.Trial.umu] at p
 refine ⟨d,?_,?_,?_⟩
 ·exact_mod_cast (show 4*S+21*d<=21*(8*z+(y-4*z))+12*max 0 Δ by omega)
 ·exact_mod_cast (show 2*W+5*d<=28*z+5*(y-4*z)+2*max 0 Δ by omega)
 ·have t:=yes eq
  unfold Cases at t
  unfold Cuts72
  exact_mod_cast t
theorem uD1G {z y Δ d S W:ℤ} {sel:FifthJet.Trial} (dn:0<=d)
 (g:4*S<=21*(8*z+(y-d))+12*max 0 Δ)
 (p:2*W<=sel.umu z (y-d) Δ):
  4*S<=21*(8*z+y)+12*max 0 Δ /\ 2*W<=sel.umu z y Δ:=by
 cases sel <;> simp only [FifthJet.Trial.umu] at * <;> omega
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
