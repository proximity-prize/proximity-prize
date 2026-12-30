import ProximityPrize.SubmissionBinaryLower.ShiftEdge73
import ProximityPrize.SubmissionBinaryLower.ProbeHasse72
set_option Elab.async false
set_option linter.all false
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
private lemma highD : (Hi).natDegree=4096:=
 udv η high7 12 (by decide) (by decide +kernel)
def Grant (S:Source F)(t:ℕ):Prop:=
 ∀i:ℕ,512*(hasseD i S.J S.e).natDegree<=1024*S.e.natDegree+t
private lemma zeroL (v:List BF64):(linear η v).coeff 0=0:=by
 by_contra ne
 obtain ⟨j,hj⟩:=usv η v 0 ne;exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
private lemma grant (f:Frame S 512 4096 Hi Lo p)
 {q:F[X]}(sp:Sparse q)(d:q.coeff 0=0)
 {t:ℕ}(g:(S.U+E*q).natDegree=(E).natDegree+t):Grant S t:=by
 let M:=Hi^(2^9)+Lo+q;have c:Sparse M:=(((ueW η high7).twist 9).add (ueW η low7)).add sp
 have b:M.coeff 0=0:=by
  unfold M;rw[coeff_add,coeff_add,coeff_zero_eq_eval_zero,eval_pow,<-coeff_zero_eq_eval_zero,zeroL,zeroL,d,zero_pow (by decide),add_zero,add_zero]
 have a:∀n,M.coeff n≠0->∃r:ℕ,n=2^r:=by
  intro n ne;exact c n (Nat.pos_of_ne_zero (fun h=>ne (h.symm ▸ b))) ne
 have de:(E).natDegree=512*S.e.natDegree:=by rw[denom_deg,one_mul,f.len]
 have id:S.J^(2^(7+2))=M*S.e^(2^(7+2))+(S.U+E*q):=by
  unfold M denom;rw[f.ej,add_pow_char_pow _ _ 2,mul_pow,f.eu,f.len,pow_one];change Hi^(2^9)*S.e^512+p^512=(Hi^(2^9)+Lo+q)*S.e^512+(Lo*S.e^512+p^512+S.e^512*q)
  ring_nf
  simp only[CharTwo.two_eq_zero (R:=F[X]),mul_zero,add_zero,zero_add]
 intro i;have h:=uAg9 M S.J S.e _ 7 i a id (by omega)
 omega
private lemma us (f:Frame S 512 4096 Hi Lo p):Pattern 512 E S.U Lo:=by simpa [jet] using f.jet_pattern (ueW η low7) 0 1 (by decide)
private lemma sc {q:F[X]}(a:Sparse q)(b:F):Sparse (C b*q):=by intro i hi hn;rw[coeff_C_mul] at hn;exact a i hi (right_ne_zero_of_mul hn)
private lemma clip (f:Frame S 512 4096 Hi Lo p) {u q:F[X]} {v:ℕ}(a:u.natDegree=(E).natDegree+v)(d:q.natDegree=v)(j:0<v) :
 ∃ z:F,z≠0 /\ (u+E*(C z*q)).natDegree<(E).natDegree+v:=by
 have e:q≠0:=by intro h;rw[h,natDegree_zero] at d;omega
 have un:u≠0:=by intro h;rw[h,natDegree_zero] at a;omega
 have b:E*q≠0:=mul_ne_zero (denom_ne S 1 f.en) e;have c:(E*q).natDegree=(E).natDegree+v:=by rw[natDegree_mul (denom_ne _ _ f.en) e,d]
 let z:=-u.leadingCoeff/(E*q).leadingCoeff;refine ⟨z,div_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr un)) (leadingCoeff_ne_zero.mpr b),?_⟩;rw[mul_left_comm]
 have le:(u+C z*(E*q)).natDegree<=(E).natDegree+v:=
  (natDegree_add_le _ _).trans (max_le a.le ((natDegree_C_mul_le _ _).trans c.le))
 by_contra! h
 have eq:=le_antisymm le h;have n:u+C z*(E*q)≠0:=by intro g;rw[g,natDegree_zero] at eq;omega
 have i:(u+C z*(E*q)).coeff (u+C z*(E*q)).natDegree≠0:=leadingCoeff_ne_zero.mpr n;apply i
 rw[eq,coeff_add,coeff_C_mul,show (E*q).coeff ((E).natDegree+v)=(E*q).leadingCoeff by rw[<-c];rfl,
   show u.coeff ((E).natDegree+v)=u.leadingCoeff by rw[<-a];rfl,
   div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),add_neg_cancel]
private lemma prod {a c:ℕ} {u:F[X]}(f:Frame S 512 4096 Hi Lo p)(b:Packed S a 0 c u):Packed S a (1*S.ℓ) c (E*u):=by simpa only[zero_add,add_zero] using (f.denom_pack 1).mul b
private lemma axes {a c t:ℕ} {v:F[X]}(f:Frame S 512 4096 Hi Lo p)(h:Packed S a 0 c 1)(j:Packed S a (1*S.ℓ) c v)(k:0<t)(d:v.natDegree=(E).natDegree+t):Axis S a (1*S.ℓ) c (512*S.e.natDegree) t:=by
 have b:(E).natDegree=512*S.e.natDegree:=by rw[denom_deg,f.len,one_mul]
 have g:=prod η f h;rw[mul_one] at g;exact ⟨⟨E,denom_ne _ _ f.en,b,g⟩,⟨v,by intro i;rw[i,natDegree_zero] at d;omega,by rw[d,b],j⟩⟩
private lemma step (t:ℕ)(c:0<t) {v g:F[X]}(d:Pattern 512 E v g)(a:v.natDegree=(E).natDegree+t):512∣t \/ t<=256 /\ ∃ j,t=2^j:=by
 by_cases h:512∣t
 .exact .inl h
 obtain ⟨j,rfl⟩:=d.degree _ a c h;have h8:j<=8:=by by_contra! b;exact h (pow_dvd_pow 2 (show 9<=j by omega))
 exact .inr ⟨Nat.pow_le_pow_right (by decide:0<2) h8,_,rfl⟩
private lemma axisQ {a c t:ℕ} {v q:F[X]}(f:Frame S 512 4096 Hi Lo p)(b:Packed S a 0 c 1)(j:Packed S a 0 c v)(l:15<t)(k:(v-q).natDegree<=15)(i:(S.U+E*q).natDegree=(E).natDegree+t):Axis S a (1*S.ℓ) c (512*S.e.natDegree) t:=by
 have uw:Packed S 0 (1*S.ℓ) 0 S.U:=by simpa [jet] using f.jet_pack (show 1<=1 by decide)
 have g:=b.mul uw;simp only[add_zero,zero_add,one_mul] at g;have h:Packed S a (1*S.ℓ) c S.U:=by simpa using g
 refine axes η f b (h.add (prod η f j)) (by omega) ?_
 have d:(E*(v-q)).natDegree<(S.U+E*q).natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le;omega
 rw[show S.U+E*v=S.U+E*q+E*(v-q) by ring,natDegree_add_eq_left_of_natDegree_lt d,i]
private lemma lower (f:Frame S 512 4096 Hi Lo p) {v:F[X]} {z:F}(d:Pattern 512 E v (Lo+C z*Hi)):(E).natDegree+128<=v.natDegree:=by
 by_contra! bad
 have nt:=leadingCoeff_ne_zero.mpr (denom_ne S 1 f.en)
 have a (i:ℕ) (lo:128<=2^i) (hi:2^i<512):
   η (atIndex low7 i)+z*η (atIndex high7 i)=0:=by
  have c:¬512∣2^i:=by have:=pow_pos (by decide:0<(2:ℕ)) i;omega
  have b:=d.at_off (2^i) c;rw[coeff_eq_zero_of_natDegree_lt (by omega),coeff_add,coeff_C_mul,uek,uek] at b
  exact (mul_eq_zero.mp b.symm).resolve_left nt
 have h1:=a 7 (by decide) (by decide)
 have h2:=a 8 (by decide) (by decide)
 have ne:atIndex low7 7*atIndex high7 8≠atIndex low7 8*atIndex high7 7:=by decide +kernel
 apply ne;apply η.injective;rw[map_mul,map_mul];linear_combination η (atIndex high7 8)*h1-η (atIndex high7 7)*h2
lemma single (f:Frame S 512 4096 Hi Lo p) {c:ℕ} {T:F[X]}(k:T.natDegree<=15)(g:Packed S 1 0 c 1)(h:Packed S 1 0 c (Hi+T))(dy:S.U.natDegree=512*S.e.natDegree+4096):
 ∃t:ℕ,128<=t/\t<4096/\(512∣t \/ t=128 \/ t=256) /\
 Axis S 1 (1*S.ℓ) c (512*S.e.natDegree) t /\ Grant S t:=by
 have i:(E).natDegree=512*S.e.natDegree:=by rw[denom_deg,one_mul,f.len]
 obtain ⟨z,_,hz⟩:=clip η f (u:=S.U) (by rw[i,dy]) (highD η) (by decide)
 have sp:=sc (ueW η high7) z;have a:=(us η f).add (f.pattern sp 1);have m:=lower η f a;let t:=(S.U+E*(C z*Hi)).natDegree-(E).natDegree;have dt:(S.U+E*(C z*Hi)).natDegree=(E).natDegree+t:=by unfold t;omega
 refine ⟨t,by omega,by omega,?_,axisQ η f g (h.scale z) (by omega) ?_ dt,
  grant η f sp (by rw[coeff_C_mul,zeroL,mul_zero]) dt⟩
 .rcases step t (by omega) a dt with d|⟨u,j,hj⟩
  .exact .inl d
  by_cases b:j<=7
  .have l:2^j<=128:=Nat.pow_le_pow_right (by decide:0<2) b
   omega
  have l:256<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (show 8<=j by omega)
  omega
 .rw[mul_add,add_sub_cancel_left]
  exact (natDegree_C_mul_le _ _).trans k
private def vec6:List BF64:=[elt 0x2cc8cf5dbb142e5b,elt 0x5aee122b95183bc9,elt 0x333953d115cfa3c5]
private lemma lower2 (f:Frame S 512 4096 Hi Lo p) {v:F[X]} {z a:F}(l:z≠0)(j:Pattern 512 E v (Lo+(C z*Sq+C a*Hi))):(E).natDegree+64<=v.natDegree:=by
 have d:readVec η 6 vec6 Sq=1:=by
  rw[ujc,ui0,show dot 6 vec6 (shift 1 high7)=1 by decide +kernel,map_one]
 have e:readVec η 6 vec6 Hi=0:=by
  rw[ui0,show dot 6 vec6 high7=0 by decide +kernel,map_zero]
 have g:readVec η 6 vec6 Lo=0:=by
  rw[ui0,show dot 6 vec6 low7=0 by decide +kernel,map_zero]
 by_contra! sm
 have c:readVec η 6 vec6 (Lo+(C z*Sq+C a*Hi))=readVec η 6 vec6 0:=by
  apply read_agree;intro i lo hi;change i<6+3 at hi;have m:(2:ℕ)^i<512:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hi
  have h: ¬512∣2^i:=fun u=> (not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
  have k:64<=(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
  have top:v.coeff ((E).natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have b:=(j.at_off _ h).symm.trans top;rw[coeff_zero];exact (mul_eq_zero.mp b).resolve_left (leadingCoeff_ne_zero.mpr (denom_ne _ _ f.en))
 rw[read_add,read_add,read_scale,read_scale,d,e,g,mul_zero,mul_one,zero_add,add_zero,read_zero] at c;contradiction
lemma double (f:Frame S 512 4096 Hi Lo p) {c:ℕ}(b:Packed S 1 0 c 1)(g:Packed S 1 0 c Hi)(dy:S.U.natDegree=512*S.e.natDegree+8192):
 ∃t:ℕ,64<=t/\t<8192/\t≠4096 /\(512∣t \/ t=64 \/ t=128 \/ t=256) /\
 Axis S 2 (1*S.ℓ) (2*c) (512*S.e.natDegree) t /\ Grant S t:=by
 have r:(E).natDegree=512*S.e.natDegree:=by rw[denom_deg,one_mul,f.len]
 have ds:(Sq).natDegree=8192:=by rw[natDegree_pow,highD];decide
 obtain ⟨z,nz,hz⟩:=clip η f (u:=S.U) (by rw[r,dy]) ds (by decide)
 have m:∃a:F,(S.U+E*(C z*Sq+C a*Hi)).natDegree<(E).natDegree+8192 /\
     (S.U+E*(C z*Sq+C a*Hi)).natDegree≠(E).natDegree+4096:=by
  by_cases i:(S.U+E*(C z*Sq)).natDegree=(E).natDegree+4096
  .obtain ⟨a,_,ha⟩:=clip η f i (highD η) (by decide)
   refine ⟨a,?_⟩;rw[mul_add,<-add_assoc];omega
  exact ⟨0,by simp only[map_zero,zero_mul,add_zero];exact ⟨hz,i⟩⟩
 obtain ⟨a,hv,hn⟩:=m;let q:=C z*Sq+C a*Hi;have sp:Sparse q:=(sc ((ueW η high7).twist 1) z).add (sc (ueW η high7) a);have k:=(us η f).add (f.pattern sp 1);have o:=lower2 η f nz k
 have w:q.coeff 0=0:=by
  unfold q
  rw[coeff_add,coeff_C_mul,coeff_C_mul,coeff_zero_eq_eval_zero,eval_pow,<-coeff_zero_eq_eval_zero,zeroL,
   zero_pow (by decide),mul_zero,mul_zero,add_zero]
 let t:=(S.U+E*q).natDegree-(E).natDegree;have dt:(S.U+E*q).natDegree=(E).natDegree+t:=by unfold t;omega
 change (S.U+E*q).natDegree<(E).natDegree+8192 at hv;change (S.U+E*q).natDegree≠(E).natDegree+4096 at hn;change (E).natDegree+64<=(S.U+E*q).natDegree at o;have l:Packed S 2 0 (2*c) 1:=by simpa only[one_pow,mul_one,mul_zero] using b.pow 2
 have s:Packed S 2 0 (2*c) Sq:=by simpa only[mul_one,mul_zero,pow_one] using g.pow 2
 have h:Packed S 2 0 (2*c) Hi:=by simpa only[mul_one,two_mul] using g.mul b
 have v:Packed S 2 0 (2*c) q:=(s.scale z).add (h.scale a);refine ⟨t,by omega,by omega,by omega,?_,axisQ η f l v (by omega) (by simp) dt,grant η f sp w dt⟩
 rcases step t (by omega) k dt with d|⟨u,j,hj⟩
 .exact .inl d
 by_cases n:j<=6
 .have l:2^j<=64:=Nat.pow_le_pow_right (by decide:0<2) n
  omega
 by_cases x:j=7
 .subst j;omega
 have l:256<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (show 8<=j by omega)
 omega
