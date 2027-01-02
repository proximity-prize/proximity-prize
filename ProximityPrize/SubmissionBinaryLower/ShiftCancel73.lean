import ProximityPrize.SubmissionBinaryLower.ShiftEdge73
import ProximityPrize.SubmissionBinaryLower.ProbeHasse72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.DE.uxY
open Fq Polynomial ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation "Hi" => linear η Os
local notation "Lo" => linear η Qm
local notation "E" => denom S 1
local notation "Sq" => (Hi^(2^1))
private lemma cAl:(Hi).natDegree=4096:=
 Kt η Os 12 (by decide) (by decide+kernel)
def dJL(S:Source F)(t:ℕ):Prop:=
 ∀i:ℕ,512*(Ny i S.J S.e).natDegree<=1024*S.e.natDegree+t
private lemma dOm(v:List BF64):(linear η v).coeff 0=0:=by
 by_contra a
 obtain⟨j,hj⟩:=usv η v 0 a
 exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
private lemma cY4(f:Frame S 512 4096 Hi Lo p)
 {q:F[X]}(sp:aa5 q)(g:q.coeff 0=0)
 {t:ℕ}(k:(S.U+E*q).natDegree=(E).natDegree+t):dJL S t:=by
 let M:=Hi^(2^9)+Lo+q
 have d:aa5 M:=(((ueW η Os).ad4 9).add (ueW η Qm)).add sp
 have c:M.coeff 0=0:=by
  unfold M;rw[coeff_add,coeff_add,coeff_zero_eq_eval_zero,eval_pow,<-coeff_zero_eq_eval_zero,dOm,dOm,g,zero_pow (by decide),add_zero,add_zero]
 have mp:∀n,M.coeff n≠0->∃r:ℕ,n=2^r:=by
  intro n a
  exact d n (Nat.pos_of_ne_zero (fun h=>a (h.symm ▸ c))) a
 have j:(E).natDegree=512*S.e.natDegree:=by rw[bhP,one_mul,f.len]
 have b:S.J^(2^(7+2))=M*S.e^(2^(7+2))+(S.U+E*q):=by
  unfold M denom
  rw[f.ej,add_pow_char_pow _ _ 2,mul_pow,f.eu,f.len,pow_one]
  change Hi^(2^9)*S.e^512+p^512=(Hi^(2^9)+Lo+q)*S.e^512+(Lo*S.e^512+p^512+S.e^512*q)
  ring_nf
  simp only[CharTwo.two_eq_zero (R:=F[X]),mul_zero,add_zero,zero_add]
 intro i
 have h:=fsl M S.J S.e _ 7 i mp b (by omega)
 omega
private lemma us(f:Frame S 512 4096 Hi Lo p):Pattern 512 E S.U Lo:=by
 simpa [LS] using f.bYU (ueW η Qm) 0 1 (by decide)
private lemma sc{q:F[X]}(d:aa5 q)(b:F):aa5 (C b*q):=by
 intro i c a
 rw[coeff_C_mul] at a
 exact d i c (right_ne_zero_of_mul a)
private lemma clip(f:Frame S 512 4096 Hi Lo p){u q:F[X]}{v:ℕ}
 (b:u.natDegree=(E).natDegree+v)(e:q.natDegree=v)(m:0<v):
 ∃ z:F,z≠0/\(u+E*(C z*q)).natDegree<(E).natDegree+v:=by
 have g:q≠0:=by intro h;rw[h,natDegree_zero] at e;omega
 have l:u≠0:=by intro h;rw[h,natDegree_zero] at b;omega
 have a:E*q≠0:=mul_ne_zero (bOT S 1 f.en) g
 have c:(E*q).natDegree=(E).natDegree+v:=by rw[natDegree_mul (bOT _ _ f.en) g,e]
 let z:= -u.leadingCoeff/(E*q).leadingCoeff
 refine⟨z,div_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr l)) (leadingCoeff_ne_zero.mpr a),?_⟩
 rw[mul_left_comm]
 have le:(u+C z*(E*q)).natDegree<=(E).natDegree+v:=
  (natDegree_add_le _ _).trans (max_le b.le ((natDegree_C_mul_le _ _).trans c.le))
 by_contra! h
 have d:=le_antisymm le h
 have n:u+C z*(E*q)≠0:=by intro j;rw[j,natDegree_zero] at d;omega
 have k:(u+C z*(E*q)).coeff (u+C z*(E*q)).natDegree≠0:=leadingCoeff_ne_zero.mpr n
 apply k
 rw[d,coeff_add,coeff_C_mul,show (E*q).coeff ((E).natDegree+v)=(E*q).leadingCoeff by rw[<-c];rfl,
   show u.coeff ((E).natDegree+v)=u.leadingCoeff by rw[<-b];rfl,
   div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr a),add_neg_cancel]
private lemma prod{a c:ℕ}{u:F[X]}(f:Frame S 512 4096 Hi Lo p)
 (b:GQ S a 0 c u):GQ S a (1*S.ℓ) c (E*u):=by
 simpa only[zero_add,add_zero] using (f.bF1 1).mul b
private lemma ae1{a c t:ℕ}{v:F[X]}(f:Frame S 512 4096 Hi Lo p)
 (h:GQ S a 0 c 1)(k:GQ S a (1*S.ℓ) c v)(l:0<t)
 (d:v.natDegree=(E).natDegree+t):abG S a (1*S.ℓ) c (512*S.e.natDegree) t:=by
 have b:(E).natDegree=512*S.e.natDegree:=by rw[bhP,f.len,one_mul]
 have g:=prod η f h
 rw[mul_one] at g
 exact⟨⟨E,bOT _ _ f.en,b,g⟩,⟨v,by intro j;rw[j,natDegree_zero] at d;omega,by rw[d,b],k⟩⟩
private lemma step(t:ℕ)(d:0<t){v g:F[X]}(e:Pattern 512 E v g)
 (a:v.natDegree=(E).natDegree+t):512∣t\/t<=256 /\ ∃ j,t=2^j:=by
 by_cases h:512∣t
 ·exact .inl h
 obtain⟨j,rfl⟩:=e.degree _ a d h
 have c:j<=8:=by by_contra! b;exact h (pow_dvd_pow 2 (show 9<=j by omega))
 exact .inr ⟨Nat.pow_le_pow_right (by decide:0<2) c,_,rfl⟩
private lemma gk5{a c t:ℕ}{v q:F[X]}(f:Frame S 512 4096 Hi Lo p)
 (b:GQ S a 0 c 1)(l:GQ S a 0 c v)(n:15<t)
 (h:(v-q).natDegree<=15)
 (k:(S.U+E*q).natDegree=(E).natDegree+t):abG S a (1*S.ℓ) c (512*S.e.natDegree) t:=by
 have m:GQ S 0 (1*S.ℓ) 0 S.U:=by simpa [LS] using f.cuM (show 1<=1 by decide)
 have g:=b.mul m
 simp only[add_zero,zero_add,one_mul] at g
 have j:GQ S a (1*S.ℓ) c S.U:=by simpa using g
 refine ae1 η f b (j.add (prod η f l)) (by omega) ?_
 have d:(E*(v-q)).natDegree<(S.U+E*q).natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  omega
 rw[show S.U+E*v=S.U+E*q+E*(v-q) by ring,natDegree_add_eq_left_of_natDegree_lt d,k]
private lemma lower(f:Frame S 512 4096 Hi Lo p){v:F[X]}{z:F}
 (k:Pattern 512 E v (Lo+C z*Hi)):(E).natDegree+128<=v.natDegree:=by
 by_contra! c
 have j:=leadingCoeff_ne_zero.mpr (bOT S 1 f.en)
 have a (i:ℕ)(lo:128<=2^i)(hi:2^i<512):
   η (Gg Qm i)+z*η (Gg Os i)=0:=by
  have h:¬512∣2^i:=by have:=pow_pos (by decide:0<(2:ℕ)) i;omega
  have b:=k.at_off (2^i) h
  rw[coeff_eq_zero_of_natDegree_lt (by omega),coeff_add,coeff_C_mul,uek,uek] at b
  exact(mul_eq_zero.mp b.symm).resolve_left j
 have d:=a 7 (by decide) (by decide)
 have e:=a 8 (by decide) (by decide)
 have g:Gg Qm 7*Gg Os 8≠Gg Qm 8*Gg Os 7:=by decide+kernel
 apply g
 apply η.injective
 rw[map_mul,map_mul]
 linear_combination η (Gg Os 8)*d-η (Gg Os 7)*e
lemma single(f:Frame S 512 4096 Hi Lo p){c:ℕ}{T:F[X]}(o:T.natDegree<=15)
 (k:GQ S 1 0 c 1)(m:GQ S 1 0 c (Hi+T))
 (dy:S.U.natDegree=512*S.e.natDegree+4096):
 ∃t:ℕ,128<=t/\t<4096/\(512∣t\/t=128\/t=256) /\
 abG S 1 (1*S.ℓ) c (512*S.e.natDegree) t/\dJL S t:=by
 have n:(E).natDegree=512*S.e.natDegree:=by rw[bhP,one_mul,f.len]
 obtain⟨z,_,hz⟩:=clip η f (u:=S.U) (by rw[n,dy]) (cAl η) (by decide)
 have h:=sc (ueW η Os) z
 have g:=(us η f).add (f.pattern h 1)
 have q:=lower η f g
 let t:=(S.U+E*(C z*Hi)).natDegree-(E).natDegree
 have a:(S.U+E*(C z*Hi)).natDegree=(E).natDegree+t:=by unfold t;omega
 refine⟨t,by omega,by omega,?_,gk5 η f k (m.scale z) (by omega) ?_ a,
  cY4 η f h (by rw[coeff_C_mul,dOm,mul_zero]) a⟩
 ·rcases step t (by omega) g a with d|⟨u,j,r⟩
  ·exact .inl d
  by_cases b:j<=7
  ·have l:2^j<=128:=Nat.pow_le_pow_right (by decide:0<2) b
   omega
  have l:256<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (show 8<=j by omega)
  omega
 ·rw[mul_add,add_sub_cancel_left]
  exact(natDegree_C_mul_le _ _).trans o
private def bxQ:List BF64:=[iU 3227057134488530523,iU 6552194486264937417,iU 3691073527086031813]
private lemma i9F(f:Frame S 512 4096 Hi Lo p){v:F[X]}{z a:F}(q:z≠0)
 (n:Pattern 512 E v (Lo+(C z*Sq+C a*Hi))):(E).natDegree+64<=v.natDegree:=by
 have g:acv η 6 bxQ Sq=1:=by
  rw[ujc,ui0,show dot 6 bxQ (shift 1 Os)=1 by decide+kernel,map_one]
 have h:acv η 6 bxQ Hi=0:=by
  rw[ui0,show dot 6 bxQ Os=0 by decide+kernel,map_zero]
 have j:acv η 6 bxQ Lo=0:=by
  rw[ui0,show dot 6 bxQ Qm=0 by decide+kernel,map_zero]
 by_contra! r
 have e:acv η 6 bxQ (Lo+(C z*Sq+C a*Hi))=acv η 6 bxQ 0:=by
  apply aLq
  intro i k c
  change i<6+3 at c
  have m:(2:ℕ)^i<512:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) c
  have l: ¬512∣2^i:=fun u=>(not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
  have o:64<=(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) k
  have b:v.coeff ((E).natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have d:=(n.at_off _ l).symm.trans b
  rw[coeff_zero]
  exact(mul_eq_zero.mp d).resolve_left (leadingCoeff_ne_zero.mpr (bOT _ _ f.en))
 rw[awk,awk,auM,auM,g,h,j,mul_zero,mul_one,zero_add,add_zero,aJP] at e
 contradiction
lemma aSv(f:Frame S 512 4096 Hi Lo p){c:ℕ}
 (n:GQ S 1 0 c 1)(o:GQ S 1 0 c Hi)
 (dy:S.U.natDegree=512*S.e.natDegree+8192):
 ∃t:ℕ,64<=t/\t<8192/\t≠4096 /\(512∣t\/t=64\/t=128\/t=256) /\
 abG S 2 (1*S.ℓ) (2*c) (512*S.e.natDegree) t/\dJL S t:=by
 have x:(E).natDegree=512*S.e.natDegree:=by rw[bhP,one_mul,f.len]
 have y:(Sq).natDegree=8192:=by rw[natDegree_pow,cAl];decide
 obtain⟨z,nz,hz⟩:=clip η f (u:=S.U) (by rw[x,dy]) y (by decide)
 have b:∃a:F,(S.U+E*(C z*Sq+C a*Hi)).natDegree<(E).natDegree+8192 /\
     (S.U+E*(C z*Sq+C a*Hi)).natDegree≠(E).natDegree+4096:=by
  by_cases r:(S.U+E*(C z*Sq)).natDegree=(E).natDegree+4096
  ·obtain⟨a,_,ha⟩:=clip η f r (cAl η) (by decide)
   refine⟨a,?_⟩
   rw[mul_add,<-add_assoc]
   omega
  exact⟨0,by simp only[map_zero,zero_mul,add_zero];exact⟨hz,r⟩⟩
 obtain⟨a,hv,hn⟩:=b
 let q:=C z*Sq+C a*Hi
 have w:aa5 q:=(sc ((ueW η Os).ad4 1) z).add (sc (ueW η Os) a)
 have v:=(us η f).add (f.pattern w 1)
 have m:=i9F η f nz v
 have D:q.coeff 0=0:=by
  unfold q
  rw[coeff_add,coeff_C_mul,coeff_C_mul,coeff_zero_eq_eval_zero,eval_pow,<-coeff_zero_eq_eval_zero,dOm,
   zero_pow (by decide),mul_zero,mul_zero,add_zero]
 let t:=(S.U+E*q).natDegree-(E).natDegree
 have g:(S.U+E*q).natDegree=(E).natDegree+t:=by unfold t;omega
 change (S.U+E*q).natDegree<(E).natDegree+8192 at hv
 change (S.U+E*q).natDegree≠(E).natDegree+4096 at hn
 change (E).natDegree+64<=(S.U+E*q).natDegree at m
 have l:GQ S 2 0 (2*c) 1:=by simpa only[one_pow,mul_one,mul_zero] using n.pow 2
 have s:GQ S 2 0 (2*c) Sq:=by simpa only[mul_one,mul_zero,pow_one] using o.pow 2
 have h:GQ S 2 0 (2*c) Hi:=by simpa only[mul_one,two_mul] using o.mul n
 have B:GQ S 2 0 (2*c) q:=(s.scale z).add (h.scale a)
 refine⟨t,by omega,by omega,by omega,?_,gk5 η f l B (by omega) (by simp) g,cY4 η f w D g⟩
 rcases step t (by omega) v g with d|⟨u,j,G⟩
 ·exact .inl d
 by_cases k:j<=6
 ·have l:2^j<=64:=Nat.pow_le_pow_right (by decide:0<2) k
  omega
 by_cases A:j=7
 ·subst j;omega
 have l:256<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (show 8<=j by omega)
 omega
